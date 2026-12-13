typedef unsigned long long word;
typedef unsigned char byte;
extern word quic_der_sig_get(const byte*,const word*,word*,byte*);
enum { CAP=112 };
static volatile byte __attribute__((aligned(8))) src[CAP],prior[CAP],dst[96];
static byte want[64];
static unsigned encode(unsigned p,unsigned j,unsigned n,unsigned hi,unsigned seed){
    for(unsigned i=0;i<32;i++)want[j+i]=0;
    src[p++]=2;src[p++]=(byte)(n+(hi>=128));
    if(hi>=128)src[p++]=0;
    for(unsigned i=0;i<n;i++){
        byte x=i?(byte)(seed+i*217+43):hi;
        src[p++]=x;
        want[j+32-n+i]=x;
    }
    return p;
}
static int one(unsigned m,unsigned n,unsigned x,unsigned y,unsigned shift,unsigned mode){
    for(unsigned i=0;i<CAP;i++)src[i]=(byte)(i*113+x+y);
    for(unsigned i=0;i<96;i++)dst[i]=(byte)(i*137+19);
    unsigned start=8+8*(shift&3);
    unsigned second=encode(start+2,0,m,x,y+shift);
    unsigned end=encode(second,32,n,y,x+shift);
    src[start]=48;
    src[start+1]=(byte)(end-start-2);
    word count=end-start;
    unsigned a=start+2;
    unsigned k=mode>10?second:a;
    int valid=mode==0;
    switch(mode){
    case 0:break;
    case 1:src[start]=49;break;
    case 2:src[start+1]++;break;
    case 3:src[start+1]--;break;
    case 4:count--;break;
    case 5:count++;src[start+1]++;break;
    case 6:case 11:src[k]=4;break;
    case 7:case 12:src[k+1]=0;break;
    case 8:case 13:src[k+2]=128;break;
    case 9:case 14:src[k+1]=34;break;
    case 10:case 15:src[k+1]=1;src[k+2]=0;break;
    case 16:count=0;break;
    case 17:count=1;break;
    case 18:count=7;break;
    case 19:count=73;break;
    case 22:case 23:case 24:case 25:case 26:case 27:break;
    case 20:case 21:k=mode==20?a:second;src[k+1]=2;src[k+2]=0;src[k+3]=127;break;
    default:return 9;
    }
    for(unsigned i=0;i<CAP;i++)prior[i]=src[i];
    word fc=mode==22||mode==26?0:mode==23?7:8+(shift&4);
    word sc=mode==24||mode==26?0:mode==25?63:64+(shift&4);
    int small=fc<8||sc<64;
    if(mode==27)valid=1;
    word bounds[]={51,count,fc,sc,62},found[]={92,~0ULL,27,13};
    word status=quic_der_sig_get((const byte*)src+start,bounds+1,found+1,(byte*)dst+16);
    if(status!=(word)small)return 1;
    if(found[0]!=92||found[1]!=(small?~0ULL:(word)valid)||found[2]!=27||found[3]!=13)return 2;
    if(bounds[0]!=51||bounds[1]!=count||bounds[2]!=fc||bounds[3]!=sc||bounds[4]!=62)return 3;
    unsigned written=valid||mode==5?64:((mode>=11&&mode<=15)||mode==21)?32:0;
    for(unsigned i=0;i<CAP;i++)if(prior[i]!=src[i])return 4;
    for(unsigned i=0;i<96;i++){
        if(i<16||i>=16+written){if(dst[i]!=(byte)(i*137+19))return 5;}
        else if(dst[i]!=want[i-16])return 6;
    }
    return 0;
}
int run(void){
    const unsigned leads[]={1,127,128,255};
    for(unsigned m=1;m<=32;m++)for(unsigned n=1;n<=32;n++)
    for(unsigned j=0;j<16;j++)for(unsigned s=0;s<8;s++){
        int r=one(m,n,leads[j&3],leads[j>>2],s,0);if(r)return r;
    }
    for(unsigned mode=1;mode<=27;mode++)for(unsigned m=1;m<=32;m++)
    for(unsigned j=0;j<16;j++)for(unsigned s=0;s<8;s++){
        int r=one(m,33-m,leads[j&3],leads[j>>2],s,mode);if(r)return 10+mode*8+r;
    }
    return 0;
}
#ifdef __APPLE__
int main(void){return run();}
#endif
