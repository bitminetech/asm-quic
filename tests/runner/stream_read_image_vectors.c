typedef unsigned long long word;
typedef unsigned char byte;
extern word quic_stream_read(const byte*,const byte*,const word*,const word*,byte*);
enum { CAP=8192, STREAM=128, OUT=2112 };
static volatile byte __attribute__((aligned(8))) state[CAP], prior[CAP], dst[OUT];
static inline byte value(unsigned i,unsigned seed){return (byte)(i*141+(i>>5)*37+seed*119);}
static void put(unsigned at,word v){for(unsigned i=0;i<8;i++)state[at+i]=(byte)(v>>(8*i));}
static unsigned chunk(unsigned j){return 1024+((j*29+11)%64)*64;}
static unsigned queue(unsigned count,unsigned seed,word base){
    for(unsigned i=0;i<CAP;i++)state[i]=value(i,seed+29);
    put(STREAM+72,count?chunk(0):0);
    put(STREAM+80,count?chunk(count-1):0);
    put(STREAM+88,base);
    unsigned n=0;
    for(unsigned j=0;j<count;j++){
        unsigned a=chunk(j),len=1+((j*11+seed*5)%31);
        put(a,j+1==count?0:chunk(j+1));
        put(a+8,len);
        for(unsigned i=0;i<len;i++)state[a+16+i]=value(n++,seed);
    }
    put(STREAM+96,base+n);
    put(STREAM+104,base);
    put(STREAM+112,base);
    for(unsigned i=0;i<CAP;i++)prior[i]=state[i];
    return n;
}
static int check(unsigned seed, word base, unsigned off,unsigned n,unsigned shift){
    unsigned b=24+shift;
    for(unsigned i=0;i<n+64;i++)dst[i]=value(i,seed+75);
    word req[]={55,base+off,n,90},ext[]={88,CAP,n+b,b,23};
    word status=quic_stream_read((const byte*)state+STREAM,(const byte*)state,req+1,ext+1,(byte*)dst);
    if(status!=0)return 1;
    if(req[0]!=55||req[1]!=base+off||req[2]!=n||req[3]!=90||
       ext[0]!=88||ext[1]!=CAP||ext[2]!=n+b||ext[3]!=b||ext[4]!=23)return 2;
    for(unsigned i=0;i<n+64;i++){
        byte want=(i>=b && i<b+n)?value(off+i-b,seed):value(i,seed+75);
        if(dst[i]!=want)return 3;
    }
    return 0;
}
static int boundary(unsigned kind,unsigned shift){
    word start=8+shift,cap=OUT,extent=CAP,off=64,n=8,expected=2;
    word head=chunk(0),tail=chunk(1);
    queue(2,0,64); /* 1 then 12 bytes */
    switch(kind){
    case 0: put(STREAM+72,0);break;
    case 1: put(STREAM+72,head+1);break;
    case 2: put(STREAM+72,CAP-8);break;
    case 3: put(STREAM+72,~7ULL);break;
    case 4: put(head+8,0);break;
    case 5: put(head+8,14);break;
    case 6: put(head+8,~0ULL);break;
    case 7: put(head,0);break;
    case 8: put(head,head);break;
    case 9: put(tail,head);break;
    case 10: put(tail+8,11);break;
    case 11: put(tail+8,13);break;
    case 12: put(tail+8,0);break;
    case 13: put(tail,tail);break;
    case 14: off=63;break;
    case 15: off=70;break;
    case 16: off=~3ULL;break;
    case 17: put(STREAM+96,1ULL<<62);break;
    case 18: extent=12;break;
    case 19: extent=head+16;break;
    case 20: extent=tail+27;break;
    case 21: put(STREAM+72,0);cap=start+n-1;expected=1;break;
    case 22: n=0;cap=start-1;expected=1;break;
    case 23: start=~0ULL;expected=1;break;
    case 24: n=~0ULL;expected=1;break;
    case 25: off=~0ULL;extent=0;n=0;cap=start;expected=0;break;
    case 26: put(STREAM+72,~0ULL);n=0;expected=0;break;
    case 27: n=1;put(tail+8,0);break;
    case 28: n=1;put(tail,~0ULL);break;
    case 29: n=1;put(STREAM+96,64+CAP+1);break;
    default: return 10;
    }
    word req[]={off,n},ext[]={extent,cap,start};
    for(unsigned i=0;i<CAP;i++)prior[i]=state[i];
    for(unsigned i=0;i<OUT;i++)dst[i]=value(i,97);
    word status=quic_stream_read((const byte*)state+STREAM,(const byte*)state,req,ext,(byte*)dst);
    if(status!=expected)return 11+kind;
    for(unsigned i=0;i<CAP;i++)if(prior[i]!=state[i])return 42;
    for(unsigned i=0;i<OUT;i++)if((expected!=2||i<start||i>=start+n)&&dst[i]!=value(i,97))return 43;
    if(req[0]!=off||req[1]!=n||ext[0]!=extent||ext[1]!=cap||ext[2]!=start)return 44;
    return 0;
}
int run(void){
    const word bases[]={0,31,0x1000000fdULL,0xfffffffff000ULL};
    const unsigned lengths[]={0,1,2,3,7,16,31,64};
    for(unsigned k=0;k<8;k++)for(unsigned t=0;t<4;t++){
        word base=bases[t];
        unsigned seed=4*k+t,sz=queue(lengths[k],seed,base);
        for(unsigned off=0;off<=sz;off++){
            unsigned rest=sz-off;
            unsigned sizes[]={0,rest?1:0,rest/2,rest,rest<33?rest:33};
            for(unsigned j=0;j<5;j++){
                int r=check(seed,base,off,sizes[j],(off+j+seed)&7);
                if(r)return r;
            }
        }
        for(unsigned i=0;i<CAP;i++)if(state[i]!=prior[i])return 4;
    }
    for(unsigned k=0;k<30;k++)for(unsigned i=0;i<8;i++){
        int r=boundary(k,i);if(r)return r;
    }
    return 0;
}
#ifdef __APPLE__
int main(void){return run();}
#endif
