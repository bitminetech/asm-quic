typedef unsigned long long word;
typedef unsigned char byte;
static byte input[320], saved[320];
#define data (input+8)
extern word quic_pb_key(const byte*, const word*, word*);
static int check(unsigned length){
    unsigned accept=length>=4 && data[0]==8 && data[1]<128 && data[2]==18 && data[3]<128 && length==4U+data[3];
    word len[3]={29,length,37};
    word out[6]={123,0x8bad9fafe35c8d7ULL,0x547254158ULL,0xc008a45ULL,0xcafebadULL,45};
    for(unsigned i=0;i<sizeof input;i++)saved[i]=input[i];
    word status=quic_pb_key(data,len+1,out+1);
    if(len[0]!=29||len[1]!=length||len[2]!=37||out[0]!=123||out[5]!=45)return 1;
    for(unsigned i=0;i<sizeof input;i++)if(saved[i]!=input[i])return 2;
    if(out[4]!=0xcafebadULL)return 3;
    if(status!=(accept?0:2))return 4;
    if(accept){
        if(out[1]!=data[1]||out[2]!=4||out[3]!=data[3])return 5;
    }else if(out[1]!=0x8bad9fafe35c8d7ULL||out[2]!=0x547254158ULL||out[3]!=0xc008a45ULL)return 6;
    return 0;
}
int run(void){
    int r;
    for(unsigned j=0;j<sizeof input;j++)input[j]=(byte)(j*137+47);
    for(unsigned t=0;t<=255;t++){
        for(unsigned n=0;n<=255;n++){
            data[0]=8;data[1]=(byte)t;data[2]=18;data[3]=(byte)n;
            if((r=check(n+4)))return r;
            if((r=check(n+3)))return 10+r;
            if((r=check(n+5)))return 20+r;
        }
    }
    for(unsigned n=0;n<=127;n++) {
        for(unsigned tag=0;tag<=255;tag++) {
            data[0]=(byte)tag;data[1]=1;data[2]=18;data[3]=(byte)n;
            if((r=check(n+4)))return 30+r;
            data[0]=8;data[2]=(byte)tag;
            if((r=check(n+4)))return 40+r;
        }
        data[0]=18;data[1]=(byte)n;data[n+2]=8;data[n+3]=2;
        if((r=check(n+4)))return 50+r;
    }
    data[0]=8;data[1]=2;data[2]=18;data[3]=33;
    for(unsigned i=0;i<=300;i++)if((r=check(i)))return 60+r;
    data[37]=8;data[38]=2;
    if((r=check(39)))return 70+r;
    data[37]=18;data[38]=0;
    if((r=check(39)))return 80+r;
    return 0;
}
#ifdef __APPLE__
int main(void){return run();}
#endif
