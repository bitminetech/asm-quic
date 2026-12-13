typedef unsigned long long word;
typedef unsigned char byte;
extern word quic_cv_put(const word*,const byte*,byte*);
enum { CAP=544 };
static volatile byte __attribute__((aligned(8))) list[CAP], hash[48];
static inline byte initial(unsigned i,unsigned seed){return (byte)(17*i+seed*23+(seed>>3));}
static inline byte digest(unsigned i,unsigned seed){
    if(seed<2)return seed?255:0;
    if(seed==2)return (byte)i;
    return (byte)(seed*37+i*113+(i>>2));
}
static int check(word role,unsigned size,unsigned seed){
    word arg[]={71,role,91};
    const char *ctx=role?"TLS 1.3, server CertificateVerify":"TLS 1.3, client CertificateVerify";
    for(unsigned j=0;j<48;j++)hash[j]=digest(j-8,seed);
    for(unsigned i=0;i<size+32;i++)list[i]=initial(i,seed);
    for(unsigned i=0;i<8;i++)list[16+i]=(byte)((word)size>>(8*i));
    word code=quic_cv_put(arg+1,(const byte*)hash+8,(byte*)list+16);
    if(code!=(size<154))return 1;
    if(arg[0]!=71||arg[1]!=role||arg[2]!=91)return 2;
    for(unsigned j=0;j<48;j++)if(hash[j]!=digest(j-8,seed))return 3;
    for(unsigned i=0;i<size+32;i++){
        unsigned j=i-16;
        byte want=initial(i,seed);
        if(j<8)want=(byte)((word)size>>(8*j));
        else if(size>=154&&j<154){
            if(j<24)want=j==8?24:j==16?130:0;
            else if(j<88)want=32;
            else if(j<121)want=(byte)ctx[j-88];
            else if(j==121)want=0;
            else want=digest(j-122,seed);
        }
        if(list[i]!=want)return 4;
    }
    return 0;
}
int run(void){
    const word roles[]={0,1,2,256,1ULL<<63,~0ULL};
    for(unsigned size=8;size<=512;size++)for(unsigned j=0;j<6;j++)
        for(unsigned k=0;k<8;k++){int r=check(roles[j],size,k);if(r)return r;}
    for(unsigned i=0;i<65536;i++){
        int r=check((word)i<<40,154+(i%8),i);if(r)return 10+r;
        r=check(0,160,i);if(r)return 20+r;
    }
    return 0;
}
#ifdef __APPLE__
int main(void){return run();}
#endif
