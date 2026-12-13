typedef unsigned long long word;
typedef unsigned char byte;
extern word quic_alpn_libp2p(const byte *,const word *,word *);
_Alignas(8) static volatile byte input[65560];
static byte expected[65560];
static const byte token[7]={6,'l','i','b','p','2','p'};
static int valid(const byte *s,unsigned n){
    if(n<4||n>65535||s[0]*256u+s[1]!=n-2)return 0;
    unsigned at=2,match=0;
    while(at<n){
        unsigned k=s[at++];
        if(!k||k>n-at)return 0;
        if(k==6){
            unsigned yes=1;
            for(unsigned i=0;i<6;i++)if(s[at+i]!=token[1+i])yes=0;
            match|=yes;
        }
        at+=k;
    }
    return match;
}
static int exercise(unsigned n,unsigned sh){
    word arg[]={98765,n,76543},out[]={54321,~0ULL,4321};
    const byte *wire=expected+sh;
    for(unsigned i=0;i<8;i++)input[i]=input[8+n+i]=0xa5;
    for(unsigned i=0;i<n;i++)input[8+i]=wire[i];
    word found=valid(wire,n);
    word status=quic_alpn_libp2p((const byte*)input+8,arg+1,out+1);
    if(status || out[1]!=found)return 1;
    if(out[0]!=54321||out[2]!=4321||arg[0]!=98765||arg[1]!=n||arg[2]!=76543)return 2;
    for(unsigned i=0;i<8;i++)if(input[i]!=0xa5||input[8+n+i]!=0xa5)return 3;
    for(unsigned i=0;i<n;i++)if(input[8+i]!=wire[i])return 3;
    return 0;
}
static void header(byte *p,unsigned n){p[0]=n>>8;p[1]=n;}
static void put(byte *p){for(unsigned i=0;i<7;i++)p[i]=token[i];}
int run(void){
    for(unsigned sh=0;sh<8;sh++){
        byte *p=expected+sh;
        header(p,7);put(p+2);
        for(unsigned n=0;n<=10;n++){int r=exercise(n,sh);if(r)return 10+r;}
        for(unsigned n=0;n<65536;n++){
            header(p,n);int r=exercise(9,sh);if(r)return 20+r;
        }
        for(unsigned k=0;k<256;k++)for(unsigned pos=0;pos<7;pos++){
            header(p,7);put(p+2);p[2+pos]=k;
            int r=exercise(9,sh);if(r)return 30+r;
        }
        for(unsigned n=0;n<=255;n++)for(unsigned j=0;j<4;j++){
            header(p,n+8);unsigned first=(j&1)?2:9;
            p[first]=n;
            for(unsigned i=0;i<n;i++)p[first+1+i]=97+i%26;
            put(p+((j&1)?3+n:2));
            if(j>=2)p[first]++;
            int r=exercise(10+n,sh);if(r)return 40+r;
        }
        for(unsigned n=65534;n<=65536;n++){
            header(p,n-2);put(p+2);
            unsigned i=9;
            while(n-i>=2){
                unsigned len=(n-i==3)?2:1;
                p[i++]=len;
                while(len--)p[i++]='a';
            }
            int r=exercise(n,sh);if(r)return 50+r;
            p[9]=0;
            r=exercise(n,sh);if(r)return 60+r;
        }
    }
    return 0;
}
#ifdef __APPLE__
int main(void){return run();}
#endif
