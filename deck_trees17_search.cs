using System;
using System.IO;
using System.Collections.Generic;

public static class DeckTrees17
{
    const int N = 17, M = 1 << N, MAXE = 136;
    static int[] pc = new int[M];
    static DeckTrees17()
    {
        for (int i = 1; i < M; i++) pc[i] = pc[i >> 1] + (i & 1);
    }
    static ulong HashCard(int[] c)
    {
        unchecked
        {
            ulong h = 1469598103934665603UL;
            for (int i = 0; i < c.Length; i++) { h ^= (ulong)c[i]; h *= 1099511628211UL; }
            return h;
        }
    }
    static int[] ReadAdj(byte[] data, int g)
    {
        int[] a = new int[N];
        for (int i = 0; i < N; i++) a[i] = (int)BitConverter.ToUInt32(data, g * 4 * N + i * 4);
        return a;
    }
    static int[] ComputeF(int[] adj)
    {
        int[] F = new int[M];
        for (int S = 1; S < M; S++)
        {
            int b = S & -S;
            int i = 0;
            while (((1 << i) & b) == 0) i++;
            int rest = S ^ b;
            F[S] = F[rest] + pc[adj[i] & rest];
        }
        return F;
    }
    static uint[] CardHashes(int[] adj)
    {
        int[] F = ComputeF(adj);
        uint[] hs = new uint[N];
        for (int v = 0; v < N; v++)
        {
            int[] c = new int[MAXE + 1];
            int bit = 1 << v;
            for (int S = 0; S < M; S++)
                if ((S & bit) == 0) c[F[S]]++;
            hs[v] = (uint)HashCard(c);
        }
        Array.Sort(hs);
        return hs;
    }
    static ulong Combine1(uint[] a)
    {
        unchecked
        {
            ulong h = 1469598103934665603UL;
            foreach (uint x in a) { h ^= x; h *= 1099511628211UL; }
            return h;
        }
    }
    static ulong Combine2(uint[] a)
    {
        unchecked
        {
            ulong h = 0x9e3779b97f4a7c15UL;
            foreach (uint x in a) { h ^= x; h *= 0x100000001b3UL; h ^= h >> 29; }
            return h;
        }
    }
    static int[][] ExactDeck(int[] adj)
    {
        int[] F = ComputeF(adj);
        int[][] cards = new int[N][];
        for (int v = 0; v < N; v++)
        {
            int[] c = new int[MAXE + 1];
            int bit = 1 << v;
            for (int S = 0; S < M; S++)
                if ((S & bit) == 0) c[F[S]]++;
            cards[v] = c;
        }
        for (int i = 0; i < N; i++)
            for (int j = i + 1; j < N; j++)
            {
                int cmp = 0;
                for (int k = 0; k <= MAXE; k++)
                    if (cards[i][k] != cards[j][k]) { cmp = cards[i][k] < cards[j][k] ? -1 : 1; break; }
                if (cmp > 0) { int[] t = cards[i]; cards[i] = cards[j]; cards[j] = t; }
            }
        return cards;
    }
    static bool SameDeck(int[][] a, int[][] b)
    {
        for (int i = 0; i < N; i++)
            for (int k = 0; k <= MAXE; k++)
                if (a[i][k] != b[i][k]) return false;
        return true;
    }
    static string Edges(int[] adj)
    {
        string s = "";
        for (int u = 0; u < N; u++)
            for (int v = u + 1; v < N; v++)
                if (((adj[u] >> v) & 1) != 0) s += "(" + u + "," + v + ")";
        return s;
    }
    public static string Run(string path)
    {
        byte[] data = File.ReadAllBytes(path);
        int G = data.Length / (4 * N);
        ulong[] h2 = new ulong[G];
        var map = new Dictionary<ulong, List<int>>();
        for (int g = 0; g < G; g++)
        {
            int[] adj = ReadAdj(data, g);
            uint[] cards = CardHashes(adj);
            ulong h1 = Combine1(cards);
            ulong hh2 = Combine2(cards);
            List<int> list;
            if (map.TryGetValue(h1, out list))
            {
                foreach (int old in list)
                    if (h2[old] == hh2 && SameDeck(ExactDeck(adj), ExactDeck(ReadAdj(data, old))))
                        return "COLLISION " + old + " " + g + "\nA " + Edges(ReadAdj(data, old)) + "\nB " + Edges(adj);
                list.Add(g);
            }
            else { list = new List<int>(); list.Add(g); map[h1] = list; }
            h2[g] = hh2;
            if (g % 2000 == 0) Console.Error.WriteLine("g=" + g);
        }
        return "NO_COLLISION graphs=" + G;
    }
}


