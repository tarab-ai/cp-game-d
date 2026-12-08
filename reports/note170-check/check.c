// Independent referee check of note 170 (game D / game J). Written from the statements only.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

static uint64_t rng = 88172645463325252ULL;
static uint64_t xr(void){ rng ^= rng<<13; rng ^= rng>>7; rng ^= rng<<17; return rng; }

// ---------- game J ----------
static long M;            // J solved on 1..M
static uint8_t *S;        // 1 if no odd square >1 divides j (index 0 => 0)
static uint8_t *J;        // 0 hole, 1 L, 2 W

static void solveJ(void){
  S = malloc(M+1); J = malloc(M+1);
  memset(S,1,M+1); S[0]=0;
  long r = (long)sqrt((double)M)+2;
  uint8_t *comp = calloc(r+1,1);
  for(long p=2;p<=r;p++) if(!comp[p]){ for(long q=p*p;q<=r;q+=p) comp[q]=1;
    if(p>2){ long s=p*p; for(long k=s;k<=M;k+=s) S[k]=0; } }
  free(comp);
  J[0]=0;
  for(long j=1;j<=M;j++){
    if(!S[j]){ J[j]=0; continue; }
    int w=0;
    for(long s=1; j%s==0 && s<j; s*=4){ long t=j-s; if(S[t] && J[t]==1){ w=1; break; } }
    J[j]= w?2:1;
  }
}

// local solver on (y, j], base: 0 = y is hole/wall, 2 = y forced W, 1 = y forced L
static uint8_t *loc; static long loccap=0;
static int localsolve(long y, long j, int base){
  long len=j-y;
  if(len+1>loccap){ loccap=len+1; loc=realloc(loc,loccap); }
  loc[0]=base;
  for(long r=1;r<=len;r++){
    long x=y+r;
    if(!S[x]){ loc[r]=0; continue; }
    int w=0;
    for(long s=1; r%s==0; s*=4){ long rr=r-s; if(rr<0) break; // landing y+rr
      if(rr==0){ if(base==1) w=1; break; }
      if(loc[rr]==1){ w=1; break; } }
    loc[r]= w?2:1;
  }
  return loc[len];
}

int main(int argc,char**argv){
  long ND = atol(argv[1]);  // game D direct bound
  M = atol(argv[2]);
  solveJ();
  // ---------- densities of J ----------
  long cps[]={1000000,10000000,100000000,200000000,400000000};
  { long ns=0,nl=0; int k=0;
    for(long j=1;j<=M;j++){ ns+=S[j]; nl+=(J[j]==1);
      if(k<5 && j==cps[k]){ double L=(double)nl/ns;
        printf("J N=%ld  dens(S)=%.7f (8/pi^2=%.7f)  L=%.6f  D-density formula=%.6f\n", j,(double)ns/j, 8/(M_PI*M_PI), L, 0.5+2/(M_PI*M_PI)*(1+L)); k++; } } }
  // ---------- game D direct ----------
  {
    uint32_t *spf = calloc(ND+1,4);
    for(long i=2;i<=ND;i++) if(!spf[i]) for(long k=i;k<=ND;k+=i) if(!spf[k]) spf[k]=i;
    uint8_t *win = calloc(ND+1,1);
    long nL=0, bad40=0, badred=0, cnt_res=0;
    long divs[4096];
    for(long n=1;n<=ND;n++){
      // square divisors s^2 | n, s>=2 : s | rad-half
      long m=n, half=1; int np=0; long ps[32]; int es[32];
      while(m>1){ long p=spf[m]; int e=0; while(m%p==0){m/=p;e++;} if(e>=2){ ps[np]=p; es[np]=e/2; np++; } }
      int nd=1; divs[0]=1;
      for(int i=0;i<np;i++){ int cur=nd; long pk=1; for(int e=1;e<=es[i];e++){ pk*=ps[i]; for(int t=0;t<cur;t++) divs[nd++]=divs[t]*pk; } }
      int lose = !win[n];
      if(lose){ nL++; for(int t=1;t<nd;t++){ long s2=divs[t]*divs[t]; if(n+s2<=ND) win[n+s2]=1; } }
      // compare with 40's classification + reduction
      int sqf = (np==0);
      int oddsq=0; for(int i=0;i<np;i++) if(ps[i]>2) oddsq=1;
      int pred;
      if(n%2==1) pred=1;
      else if(n%4==2) pred = sqf ? 1 : 0;   // n = 2m: squarefree iff no odd square
      else if(oddsq) pred=0;
      else { long j=n/4; cnt_res++; if(j>M){ pred=-1; } else pred = (J[j]==1); if(!S[j]) badred++; }
      if(pred>=0 && pred!=lose) bad40++;
      if(n==1000000||n==10000000||n==ND) printf("D N=%ld  losing density=%.6f  mismatches vs 40+reduction=%ld\n",n,(double)nL/n,bad40);
    }
    free(spf); free(win);
    printf("D: residual n checked=%ld, residual with j not in S=%ld\n",cnt_res,badred);
  }
  // ---------- Lemma A and A' (4-window) ----------
  { long nA=0,vA=0,nA4=0,vA4=0;
    for(long y=8;y<=M;y+=4){
      int ok8=1; for(int k=0;k<=7;k++) if(!S[y-k]){ok8=0;break;}
      int ok4=1; for(int k=0;k<=3;k++) if(!S[y-k]){ok4=0;break;}
      if(ok8){ nA++; if(J[y]!=2) vA++; }
      if(ok4){ nA4++; if(J[y]!=2) vA4++; }
    }
    printf("Lemma A (8-window): %ld instances, %ld violations;  4-window variant: %ld instances, %ld violations\n",nA,vA,nA4,vA4);
  }
  // ---------- Lemma B via cut solvers; Lemma C frequencies ----------
  { int CMAX=13; long surv_clean[20]={0}, surv_hole[20]={0}, surv_either[20]={0};
    long ns=0, disC=0, disH=0, disB=0, tested=0, testedH=0, testedB=0;
    long NS = 400000; long lo = M/2;
    for(long it=0; it< NS + 300000; it++){
      long j = (it<300000) ? it+1 : lo + (long)(xr()%(uint64_t)(M-lo));
      if(!S[j]) continue; ns++;
      int fc=-1, fh=-1; long p4=4;
      for(int c=1;c<=CMAX;c++,p4*=4){
        long y=(j/p4)*p4;
        if(fh<0 && (y==0 || !S[y])) fh=c;
        if(fc<0 && y>=8){ int ok=1; for(int k=0;k<=7;k++) if(!S[y-k]){ok=0;break;} if(ok) fc=c; }
      }
      for(int C=1;C<=CMAX;C++){ if(fc<0||fc>C) surv_clean[C]++; if(fh<0||fh>C) surv_hole[C]++; if((fc<0||fc>C)&&(fh<0||fh>C)) surv_either[C]++; }
      if(fc>0 && fc<=9){ long p=1; for(int i=0;i<fc;i++) p*=4; long y=(j/p)*p; tested++;
        if(localsolve(y,j,2)!=J[j]) disC++; }
      if(fh>0 && fh<=9){ long p=1; for(int i=0;i<fh;i++) p*=4; long y=(j/p)*p; testedH++;
        if(localsolve(y,j,0)!=J[j]) disH++; }
      // pure Lemma B: any c<=7, give the true outcome of y_c as base
      { int c = 1 + (int)(xr()%7); long p=1; for(int i=0;i<c;i++) p*=4; long y=(j/p)*p; int base = (y==0)?0:J[y];
        testedB++; if(localsolve(y,j,base)!=J[j]) disB++; }
    }
    printf("Cut solver, clean cut + Lemma A: %ld tested, %ld disagreements\n",tested,disC);
    printf("Cut solver, hole cut (178):      %ld tested, %ld disagreements\n",testedH,disH);
    printf("Cut solver, Lemma B with true y_c outcome, random c<=7: %ld tested, %ld disagreements\n",testedB,disB);
    printf("Lemma C, j in S uniform on [M/2,M] (+ j<=3e5): fraction with no clean / no hole / neither among y_1..y_C\n");
    for(int C=1;C<=CMAX;C++) printf("  C=%2d  %.5f  %.5f  %.5f\n",C,(double)surv_clean[C]/ns,(double)surv_hole[C]/ns,(double)surv_either[C]/ns);
  }
  // Euler product g = prod_{p odd}(1-8/p^2)
  { double g=1; long r=10000000; uint8_t*c=calloc(r+1,1);
    for(long p=2;p<=r;p++) if(!c[p]){ for(long q=p*p;q<=r;q+=p) c[q]=1; if(p>2) g*=1-8.0/((double)p*p);}
    printf("g_inf = prod_{p odd}(1-8/p^2) ~ %.6f\n",g); }
  return 0;
}
