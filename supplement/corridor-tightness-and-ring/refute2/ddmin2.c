// Independent exact minimisation of max(TB,B) over type down-sets.
// Down-set = order ideal of P={(b,a): b,a>=0, 1<=b+a<=n-1} (componentwise order).
// Enumerated as a lattice path: for each a-row ... here we use rows: R_a = number of b with (b,a) in T.
// row a holds (b,a) for b in [lo_a, R_a-1+lo_a]... we use simpler: L_a = max b+1 with (b,a) in T, (b,a) in T iff b < L_a,
// with exception (0,0) not in P. Down-set: L_a nonincreasing in a (for a>=1), L_0 arbitrary-ish:
// (b,0) for b>=1 in T iff b< L_0; (0,a) a>=1 in T iff L_a>=1. Constraint: (b,a) in T with a>=1 needs (b,a-1): for a=1, b>=1 needs b<L_0; b=0 fine.
// So L_1 <= max(L_0,1) ; L_a<=L_{a-1} for a>=2; b+a<=n-1 => L_a <= n-a (and L_0<=n since b<=n-1).
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64;
int n; u64 Cb[80][80]; int p[80]; int L[80];
u64 best; int bestL[80]; long long nodes; long long cntall;
u64 C(int a,int b){ if(b<0||a<0||b>a) return 0; return Cb[a][b]; }
// evaluate fully: TB and B
u64 evalfull(u64 *tbo,u64 *bo){
  u64 tb=0,bb=0;
  for(int k=1;k<=n;k++){
    int pk = (k<n)?p[k]:0;
    u64 w = (k==1)?1: (p[k-1]>1?p[k-1]:1);
    tb += w*C(n-pk,k-pk);
    if(k>=2){ u64 t=(u64)p[k-1]*C(n,k); if(t>bb) bb=t; }
  }
  *tbo=tb;*bo=bb; return tb>bb?tb:bb;
}
int mode; // 0: full enumeration (count & min), 1: B&B with prune at threshold
u64 thr;
u64 term(int k){int pk=(k<n)?p[k]:0; u64 w=(k==1)?1:(p[k-1]>1?p[k-1]:1); return w*C(n-pk,k-pk);}
int bbmode=0; u64 cntbelow=0;
void rec2(int a,u64 tb,u64 bb){
  nodes++;
  u64 lb=tb>bb?tb:bb; if(lb>=best && !(bbmode==2)) return; if(bbmode==2 && lb>=thr) return;
  if(a==n){u64 t2,b2; u64 v=evalfull(&t2,&b2); cntall++; if(bbmode==2){ if(v<thr) cntbelow++; } if(v<best){best=v; for(int i=0;i<n;i++) bestL[i]=L[i];} return;}
  int maxL=n-a; int ub; if(a==0) ub=maxL; else if(a==1) ub=(L[0]>1?L[0]:1); else ub=L[a-1]; if(ub>maxL) ub=maxL;
  for(int l=(a==0?1:0);l<=ub;l++){ for(int b=0;b<l;b++) if(b+a>=1) p[b+a]++; L[a]=l;
    u64 tb2=tb, bb2=bb; if(a>=1){ tb2+=term(a); u64 t=(u64)p[a]*C(n,a+1); if(t>bb2) bb2=t; }
    rec2(a+1,tb2,bb2);
    for(int b=0;b<l;b++) if(b+a>=1) p[b+a]--; }
  L[a]=0;
}
void rec(int a){
  nodes++;
  if(a==n){ // rows 0..n-1 decided (row a has b<=n-1-a)
    u64 tb,bb; u64 v=evalfull(&tb,&bb); cntall++;
    if(v<best){best=v; for(int i=0;i<n;i++) bestL[i]=L[i];}
    return;
  }
  int maxL = n-a; // b <= n-1-a
  int ub;
  if(a==0) ub=maxL; else if(a==1) ub = (L[0]>1?L[0]:1); else ub=L[a-1];
  if(ub>maxL) ub=maxL;
  for(int l=0;l<=ub;l++){
    // add row a cells (b,a), b<l, skipping (0,0)
    for(int b=0;b<l;b++) if(b+a>=1) p[b+a]++;
    L[a]=l;
    // pruning (mode1): lower bound using only rows fixed? p_k grows as rows added; TB terms not monotone in p! so no pruning in row order; just full enumeration
    rec(a+1);
    for(int b=0;b<l;b++) if(b+a>=1) p[b+a]--;
  }
  L[a]=0;
}
int main(int argc,char**argv){
  int n0=atoi(argv[1]), n1=atoi(argv[2]);
  for(int i=0;i<80;i++){Cb[i][0]=1; for(int j=1;j<=i;j++) Cb[i][j]=Cb[i-1][j-1]+(j<=i-1?Cb[i-1][j]:0);}
  for(n=n0;n<=n1;n++){
    for(int i=0;i<80;i++)p[i]=0;
    best=~0ULL; nodes=0; cntall=0;
    if(argc>3){bbmode=atoi(argv[3]); thr=1ULL<<(n-1); if(bbmode==2) best=~0ULL; rec2(0,0,0);} else rec(0);
    printf("n=%d downsets=%lld min max(TB,B)=%llu  2^(n-1)=%llu  %s  L=",n,cntall,best,1ULL<<(n-1), best>=(1ULL<<(n-1))?"OK":"FAIL");
    for(int i=0;i<n;i++)printf("%d ",bestL[i]); printf(" nodes=%lld below=%llu\n",nodes,cntbelow); cntbelow=0; fflush(stdout);
  }
}
