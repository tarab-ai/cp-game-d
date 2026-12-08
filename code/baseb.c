/* Game J_b on S = {n >= 1 : no odd prime square divides n}: move x -> x - b^a with b^a | x, landing in S.
   Reports losing share of S up to N, for several N. Also the pure (-1)-game (b = 0 means only the move -1). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc, char **argv) {
    long N = atol(argv[1]); long b = atol(argv[2]);
    unsigned char *S = malloc(N + 1), *lose = calloc(N + 1, 1);
    memset(S, 1, N + 1); S[0] = 0;
    for (long p = 3; p * p <= N; p += 2) for (long m = p * p; m <= N; m += p * p) S[m] = 0;
    long cs = 0, cl = 0, next = 1000000;
    for (long x = 1; x <= N; x++) {
        if (S[x]) {
            int win = 0;
            if (lose[x - 1]) win = 1;                 /* a = 0; lose[0] = 0 and S[0] = 0 */
            if (!win && b >= 2) for (long d = b; d < x && x % d == 0; d *= b) if (lose[x - d]) { win = 1; break; }
            lose[x] = !win; cs++; cl += !win;
        }
        if (x == next || x == N) { printf("b=%ld N=%ld dens(S)=%.7f share=%.6f\n", b, x, (double)cs / x, (double)cl / cs); next *= 10; }
    }
    return 0;
}
