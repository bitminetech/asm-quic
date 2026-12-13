typedef unsigned long long word;
typedef unsigned char byte;
_Alignas(64) static volatile byte data[65608];
static byte original[65608];
extern word quic_sigalgs_ok(const byte*,const word*,word*);
static int check(unsigned n,unsigned slot){
    unsigned shift=8*slot;
    const byte *s=original+shift;
    unsigned expected=0;
    if(n>=4 && n<=65535 && !(n&1) && (unsigned)(s[0]*256+s[1])==n-2){
        for(unsigned i=2;i<n;i+=2)if(s[i]==4 && s[i+1]==3)expected=1;
    }
    word arg[3]={12345,n,321},out[3]={0xabcd,0xffff,0x2345};
    unsigned end=n+shift+8;
    for(unsigned i=0;i<end;i++)data[i]=original[i];
    word status=quic_sigalgs_ok((const byte*)data+shift,arg+1,out+1);
    if(status||out[1]!=expected)return 1;
    if(arg[0]!=12345||arg[1]!=n||arg[2]!=321||out[0]!=0xabcd||out[2]!=0x2345)return 2;
    for(unsigned i=0;i<end;i++)if(data[i]!=original[i])return 3;
    return 0;
}
static int one(unsigned n,unsigned slot,unsigned declared,unsigned pos){
    unsigned shift=8*slot;
    for(unsigned i=0;i<n+shift+8;i++)original[i]=(byte)(39*i+22);
    byte *p=original+shift;
    p[0]=declared>>8;p[1]=declared;
    if(pos<=n+2){p[pos]=4;p[pos+1]=3;}
    return check(n,slot);
}
int run(void){
    word n0=0,found=999;
    if(quic_sigalgs_ok((const byte*)0,&n0,&found)||found||n0)return 99;
    const byte example[][6]={{0,2,4,3},{0,2,4,4},{0,4,8,7,4,3},{0,4,4,3,8,7},
      {0,3,4,3,0},{0,2,4,3,0,0},{0,4,4,3},{0,0}};
    const unsigned lengths[]={4,4,6,6,5,6,4,2};
    for(unsigned i=0;i<8;i++){
        for(unsigned j=0;j<6;j++)original[j+8*i]=example[i][j];
        int r=check(lengths[i],i);if(r)return 80+r;
    }
    for(unsigned n=0;n<=128;n++)for(unsigned shift=0;shift<8;shift++){
        for(unsigned pos=2;pos<=n+2;pos++){
            int r=one(n,shift,(n-2)&65535,pos);if(r)return r;
        }
        int r=one(n,shift,(n-1)&65535,2);if(r)return 10+r;
        r=one(n,shift,(n-3)&65535,2);if(r)return 20+r;
    }
    for(unsigned i=0;i<65536;i++){
        int r=one(4,i%8,i,2);if(r)return 30+r;
    }
    const unsigned edges[]={254,255,256,257,258,65532,65533,65534,65535,65536};
    for(unsigned j=0;j<10;j++)for(unsigned shift=0;shift<8;shift++){
        unsigned n=edges[j];
        int r=one(n,shift,n-2,2);if(r)return 40+r;
        r=one(n,shift,n-2,n-2);if(r)return 50+r;
        r=one(n,shift,n-2,n+2);if(r)return 60+r;
    }
    return 0;
}
#ifdef __APPLE__
int main(void){return run();}
#endif
