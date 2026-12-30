#include <gmpxx.h>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
using namespace std;
bool prime_trial(uint64_t q){
    if(q<2) return false;
    if(q%2==0) return q==2;
    for(uint64_t d=3;d<=q/d;d+=2)if(q%d==0)return false;
    return true;
}
int main(int argc,char**argv){
    if(argc!=2) return 2;
    ifstream in(argv[1]); if(!in) return 3;
    mpz_class prior_h,prior; mpz_ui_pow_ui(prior_h.get_mpz_t(),1650572839673UL,541);
    prior=16*prior_h/3;
    mpz_class original=prior;
    unsigned long index,q,r,expected=13964;
    while(in>>index>>q>>r){
        assert(index==expected++ && r>0 && r<=1000 && q>137 && q<(1UL<<44) && prime_trial(q));
        mpz_class h,p,hi,Xnum,Xden;
        mpz_ui_pow_ui(h.get_mpz_t(),q,r);
        p=2*h+1; hi=16*h/3;
        assert(p<=prior+1 && hi>prior);
        assert(h*h>p && hi<3*p);
        // exact project's ratio-window inequality X_j < 2h <= (16/15) X_j
        mpz_ui_pow_ui(Xnum.get_mpz_t(),5,index);
        mpz_ui_pow_ui(Xden.get_mpz_t(),2,index);
        mpz_mul_2exp(Xnum.get_mpz_t(),Xnum.get_mpz_t(),3500);
        assert(Xnum < 2*h*Xden && 15*2*h*Xden<=16*Xnum);
        mpz_class base=2,exp=2*h/q,w,t,gg;
        mpz_powm(w.get_mpz_t(),base.get_mpz_t(),exp.get_mpz_t(),p.get_mpz_t());
        mpz_powm_ui(t.get_mpz_t(),w.get_mpz_t(),q,p.get_mpz_t());
        mpz_class wm=w-1;mpz_gcd(gg.get_mpz_t(),wm.get_mpz_t(),p.get_mpz_t());
        assert(t==1 && gg==1);
        prior=hi; string v=prior.get_str();
        cout<<"PASS j="<<index<<" q="<<q<<" r="<<r<<" upper="<<v[0]<<"."<<v.substr(1,15)<<"e"<<v.size()-1<<" cutoff 2^"<<mpz_sizeinbase(prior.get_mpz_t(),2)-1<<endl;
    }
    assert(in.eof() && expected>13964);
    cout<<"ENDPOINT "<<prior<<endl;
    cout<<"ROWS "<<expected-13964<<endl;
    mpq_class ratio(prior,original);cout<<"RATIO_APPROX "<<ratio.get_d()<<endl;
}
