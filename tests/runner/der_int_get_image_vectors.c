typedef unsigned long long word;
typedef unsigned char byte;
extern word quic_der_int_get(const byte*,const word*,word*,byte*);
enum { CAP=288 };
static volatile byte __attribute__((aligned(8))) src[CAP], before[CAP], dst[64];
static inline byte fill(unsigned j){return (byte)(91+j*203);}
static int check(unsigned pos,unsigned tag,unsigned n,unsigned hi,unsigned lo,
                 word count,word start,word nextCap,word dstCap){
    src[pos]=(byte)tag;src[pos+1]=(byte)n;src[pos+2]=(byte)hi;src[pos+3]=(byte)lo;
    for(unsigned j=0;j<CAP;j++)before[j]=src[j];
    for(unsigned j=0;j<64;j++)dst[j]=fill(j);
    word req[6]={11,count,start,nextCap,dstCap,89},next[4]={45,~0ULL,72,91};
    word status=quic_der_int_get((const byte*)src,req+1,next+1,(byte*)dst+16);
    int small=nextCap<8||dstCap<32;
    if(status!=(word)small)return 1;
    if(req[0]!=11||req[1]!=count||req[2]!=start||req[3]!=nextCap||req[4]!=dstCap||req[5]!=89)return 2;
    if(next[0]!=45||next[2]!=72||next[3]!=91)return 3;
    int accept=!small&&start==pos&&tag==2&&pos+2+n<=count&&n>0&&
        ((n<=32&&hi>0&&hi<128)||(n>=2&&n<=33&&hi==0&&lo>=128));
    if(next[1]!=(small?~0ULL:accept?pos+2+n:0))return 4;
    for(unsigned j=0;j<CAP;j++)if(src[j]!=before[j])return 5;
    for(unsigned j=0;j<64;j++){
        byte expected=fill(j);
        if(accept&&j>=16&&j<48){
            unsigned left=48-j;
            expected=left>n?0:before[pos+2+n-left];
        }
        if(dst[j]!=expected)return 6;
    }
    return 0;
}
int run(void){
    for(unsigned j=0;j<CAP;j++)src[j]=fill(j+7);
    const unsigned widths[]={1,2,32,33};
    for(unsigned w=0;w<4;w++)for(unsigned i=0;i<65536;i++){
        unsigned p=i&15;
        int r=check(p,2,widths[w],i>>8,i&255,CAP,p,8,32);
        if(r)return r;
    }
    for(unsigned i=0;i<256;i++)for(unsigned p=0;p<16;p++){
        int r=check(p,i,1,1,0,p+3,p,16,40);
        if(r)return r+10;
        r=check(p,2,i,1,128,p+2+i,p,8,32);
        if(r)return r+20;
        r=check(p,2,i,0,128,p+2+i,p,8,32);
        if(r)return r+30;
    }
    for(unsigned n=0;n<36;n++)for(unsigned k=0;k<=37;k++)for(unsigned p=0;p<8;p++){
        int r=check(p,2,n,(p&1)?0:1,255,p+k,p,8,32);
        if(r)return r+40;
    }
    for(unsigned i=0;i<=16;i++)for(unsigned j=0;j<=40;j++){
        int r=check(3,2,33,0,128,CAP,3,i,j);
        if(r)return r+50;
        r=check(3,2,33,0,128,0,~0ULL,i,j);
        if(r)return r+60;
    }
    return 0;
}
#ifdef __APPLE__
int main(void){return run();}
#endif
