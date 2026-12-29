#include <gmpxx.h>
#include <array>
#include <iostream>
using namespace std;
using P = array<int,5>;
int type(P f,int p){
 for(int a=0;a<p;a++){
  int s=1;
  for(int i=4;i>=0;i--) s=(s*a+f[i])%p;
  if(!s)return 0;
 }
 auto mul=[&](P a,P b){
  P c{};
  for(int j=4;j>=0;j--){
   int last=c[4];
   for(int i=4;i>=0;i--) c[i]=((i?c[i-1]:0)+b[j]*a[i]+last*(p-f[i]))%p;
  }
  return c;
 };
 const P x{0,1}; P y=x;
 for(int j=1;j<=6;j++){
  P z{1};
  for(int e=p;e;e>>=1){if(e&1)z=mul(z,y);y=mul(y,y);}
  y=z;
  if(j==5&&y==x)return 1;
  if(j==6&&y==x)return 2;
 }
 return 0;
}
int main(){
 cout << "m,p5,p23,sqrt_D_if_square\n";
 for(int m=1;m<=10000;m++){
  array<mpz_class,5> A;
  for(int j=1;j<=5;j++){
   mpz_class t,d;
   mpz_ui_pow_ui(t.get_mpz_t(),3,m*j);
   mpz_ui_pow_ui(d.get_mpz_t(),2,m*j);
   A[5-j]=t/d;
  }
  mpz_class D=A[3]-A[4]*A[4];
  int p5=0,p23=0;
  for(int p=2;p<300;p++){
   bool prime=true;
   for(int e=2;e*e<=p;e++) if(!(p%e)) prime=false;
   if(!prime)continue;
   P f;
   for(int i=0;i<5;i++) f[i]=mpz_fdiv_ui(A[i].get_mpz_t(),p);
   int code=type(f,p);
   if(code==1&&!p5) p5=p;
   if(code==2&&!p23) p23=p;
   if(p5&&p23) break;
  }
  if(!p5||!p23) return 1;
  cout<<m<<','<<p5<<','<<p23<<',';
  if(mpz_perfect_square_p(D.get_mpz_t())) cout<<sqrt(D);
  cout<<'\n';
 }
 return 0;
}
