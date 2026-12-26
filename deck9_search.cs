using System;
using System.IO;
using System.Collections.Generic;

public static class Deck9
{
    static int[] pc = new int[512];
    static Deck9()
    {
        for (int i = 0; i < 512; i++)
        {
            int x = i, c = 0;
            while (x != 0) { c += x & 1; x >>= 1; }
            pc[i] = c;
        }
    }

    static ulong HashCard(int[] c)
    {
        unchecked
        {
            ulong h = 1469598103934665603UL;
            for (int i = 0; i < c.Length; i++)
            {
                h ^= (ulong)c[i];
                h *= 1099511628211UL;
            }
            return h;
        }
    }

    static int[] ReadAdj(byte[] data, int g)
    {
        int[] a = new int[9];
        for (int i = 0; i < 9; i++)
            a[i] = BitConverter.ToUInt16(data, g * 18 + i * 2);
        return a;
    }

    static int[] ComputeF(int[] adj)
    {
        int[] F = new int[512];
        for (int S = 1; S < 512; S++)
        {
            int b = S & -S;
            int i = 0;
                while (((1 << i) & b) == 0) i++;
            int rest = S ^ b;
            F[S] = F[rest] + pc[adj[i] & rest];
        }
        return F;
    }

    static ulong[] CardHashes(int[] adj)
    {
        int[] F = ComputeF(adj);
        ulong[] hs = new ulong[9];
        for (int v = 0; v < 9; v++)
        {
            int[] c = new int[37];
            int bit = 1 << v;
            for (int S = 0; S < 512; S++)
                if ((S & bit) == 0) c[F[S]]++;
            hs[v] = HashCard(c);
        }
        return hs;
    }

    static void Sort(ulong[] a)
    {
        Array.Sort(a);
    }

    static ulong Combine1(ulong[] a)
    {
        unchecked
        {
            ulong h = 1469598103934665603UL;
            foreach (ulong x in a) { h ^= x; h *= 1099511628211UL; }
            return h;
        }
    }
    static ulong Combine2(ulong[] a)
    {
        unchecked
        {
            ulong h = 0x9e3779b97f4a7c15UL;
            foreach (ulong x in a) { h ^= (x + 0x9e3779b97f4a7c15UL + (h << 6) + (h >> 2)); h *= 0x100000001b3UL; }
            return h;
        }
    }

    static int[][] ExactDeck(int[] adj)
    {
        int[] F = ComputeF(adj);
        int[][] cards = new int[9][];
        for (int v = 0; v < 9; v++)
        {
            int[] c = new int[37];
            int bit = 1 << v;
            for (int S = 0; S < 512; S++)
                if ((S & bit) == 0) c[F[S]]++;
            cards[v] = c;
        }
        // sort rows lexicographically
        for (int i = 0; i < 9; i++)
            for (int j = i + 1; j < 9; j++)
            {
                int cmp = 0;
                for (int k = 0; k < 37; k++)
                {
                    if (cards[i][k] != cards[j][k]) { cmp = cards[i][k] < cards[j][k] ? -1 : 1; break; }
                }
                if (cmp > 0) { int[] tmp = cards[i]; cards[i] = cards[j]; cards[j] = tmp; }
            }
        return cards;
    }

    static bool SameDeck(int[][] a, int[][] b)
    {
        for (int i = 0; i < 9; i++)
            for (int k = 0; k < 37; k++)
                if (a[i][k] != b[i][k]) return false;
        return true;
    }

    static string Edges(int[] adj)
    {
        string s = "";
        for (int u = 0; u < 9; u++)
            for (int v = u + 1; v < 9; v++)
                if (((adj[u] >> v) & 1) != 0) s += "(" + u + "," + v + ")";
        return s;
    }

    public static string Run(string path)
    {
        byte[] data = File.ReadAllBytes(path);
        int G = data.Length / 18;
        ulong[] h2 = new ulong[G];
        var map = new Dictionary<ulong, List<int>>();
        for (int g = 0; g < G; g++)
        {
            int[] adj = ReadAdj(data, g);
            ulong[] cards = CardHashes(adj);
            Sort(cards);
            ulong h1 = Combine1(cards);
            ulong hh2 = Combine2(cards);
            List<int> list;
            if (map.TryGetValue(h1, out list))
            {
                foreach (int old in list)
                {
                    if (h2[old] == hh2)
                    {
                        int[] adj2 = ReadAdj(data, old);
                        int[][] d1 = ExactDeck(adj);
                        int[][] d2 = ExactDeck(adj2);
                        if (SameDeck(d1, d2))
                        {
                            return "COLLISION " + old + " " + g + "\nA " + Edges(adj2) + "\nB " + Edges(adj);
                        }
                    }
                }
                list.Add(g);
            }
            else
            {
                list = new List<int>();
                list.Add(g);
                map[h1] = list;
            }
            h2[g] = hh2;
        }
        return "NO_COLLISION graphs=" + G;
    }
}
