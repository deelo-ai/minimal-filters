// Independent search over type down-sets for the POI_n counting bound.
// usage: dsearch n prune(0/1)
#include <stdio.h>
#include <stdlib.h>
typedef long long ll; typedef __int128 i128;
int n, prune; ll Cb[64][64]; int H[64]; int p[64]; ll target; ll nodes=0, leaves=0, bad=0; ll minval;
ll C(int a,int b){ if(b<0||a<0||b>a) return 0; return Cb[a][b]; }
// p[k] for k=1..n-1 : count of b<=k with type (b,k-b) present
void compute_p(int upto){ // columns 0..upto set
  for(int k=1;k<n;k++){ int c=0; for(int b=0;b<=upto && b<=k;b++){ int a=k-b; if(b==0){ if(a>=1 && a<=H[0]) c++; } else { if(H[b]>=0 && a<=H[b]) c++; } } p[k]=c; }
}
ll evalTB(){ ll s=0; for(int k=1;k<=n;k++){ int g=(k<n)?p[k]:0; ll w=(k==1)?1:(p[k-1]>1?p[k-1]:1); s+=w*C(n-g,k-g);} return s; }
ll evalB(){ ll m=0; for(int k=2;k<=n;k++){ ll v=(ll)p[k-1]*C(n,k); if(v>m)m=v;} return m; }
void dfs(int b){
  nodes++;
  // partial bound: columns 0..b-1 fixed => p[1..b-1] final
  if(prune && b>=1){ compute_p(b-1); int fin=b-1; ll tb=0, bb=0;
    for(int k=1;k<=fin && k<n;k++){ ll w=(k==1)?1:(p[k-1]>1?p[k-1]:1); tb+=w*C(n-p[k],k-p[k]); }
    for(int k=2;k-1<=fin && k<=n;k++){ ll v=(ll)p[k-1]*C(n,k); if(v>bb)bb=v; }
    if(tb>=target||bb>=target) return; }
  if(b==n){ compute_p(n-1); leaves++; ll tb=evalTB(), bb=evalB(); ll v=tb>bb?tb:bb; if(v<minval)minval=v; if(v<target){bad++; if(bad<=3){printf("BAD val=%lld TB=%lld B=%lld H=",v,tb,bb); for(int i=0;i<n;i++)printf("%d ",H[i]); printf("\n");}} return; }
  int lo,hi;
  if(b==0){ lo=0; hi=n-1; }
  else { int prev=H[b-1]; if(b==1) hi = prev; else hi=prev; if(hi>n-1-b) hi=n-1-b; lo=-1; if(b>=2 && H[b-1]<0){ hi=-1; } }
  for(int h=lo;h<=hi;h++){ H[b]=h; dfs(b+1); }
}
int main(int argc,char**argv){ n=atoi(argv[1]); prune=atoi(argv[2]);
  for(int i=0;i<64;i++){Cb[i][0]=1; for(int j=1;j<=i;j++) Cb[i][j]=Cb[i-1][j-1]+(j<=i-1?Cb[i-1][j]:0);}
  target=1LL<<(n-1); minval=1LL<<62; dfs(0);
  printf("n=%d prune=%d nodes=%lld leaves=%lld bad=%lld min_over_leaves=%lld target=%lld\n",n,prune,nodes,leaves,bad,minval,target); }
