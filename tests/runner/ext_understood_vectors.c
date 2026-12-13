typedef unsigned long long word;
typedef unsigned char byte;
extern word quic_ext_understood(const byte *, const word *, word *);
static word allowed(unsigned x) {
    switch(x) {
        case 0x551d0e: case 0x551d0f: case 0x551d11:
        case 0x551d13: case 0x551d23: case 0x551d25:
            return 1;
        default: return 0;
    }
}
static int check(const byte *oid,word n,word expected) {
    word len[3]={1,n,3}, out[3]={4,~expected,6};
    if(quic_ext_understood(oid,len+1,out+1)) return 1;
    if(out[1]!=expected || out[0]!=4 || out[2]!=6) return 2;
    if(len[0]!=1 || len[1]!=n || len[2]!=3) return 3;
    return 0;
}
int run(void) {
    _Alignas(8) byte buf[16];
    for(unsigned x=0;x<0x1000000;x++){
        byte *p=buf+8;
        p[-1]=0x3a; p[0]=x>>16; p[1]=x>>8; p[2]=x; p[3]=0xa3;
        int rc=check(p,3,allowed(x));
        if(rc) return rc;
        if(p[-1]!=0x3a || p[3]!=0xa3 || (((unsigned)p[0]<<16)|(p[1]<<8)|p[2])!=x) return 4;
    }
    for(unsigned i=0;i<16;i++) buf[i]=0;
    buf[0]=0x55; buf[1]=0x1d; buf[2]=0x0e;
    for(unsigned n=0;n<=16;n++){
        int rc=check(n?buf:(const byte*)0,n,n==3);
        if(rc) return rc+10;
    }
    return 0;
}
#ifdef __APPLE__
#include <sys/mman.h>
#include <unistd.h>
static int guard(void){
    long size=sysconf(_SC_PAGESIZE);
    if(size<=0) return 21;
    byte *m=mmap(0,size*2,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANON,-1,0);
    if(m==MAP_FAILED || mprotect(m+size,size,PROT_NONE)) return 22;
    for(unsigned i=0;i<256;i++){
        byte *p=m+size-8;
        p[0]=0x55; p[1]=0x1d; p[2]=i;
        if(mprotect(m,size,PROT_READ)) return 23;
        if(check(p,3,allowed(0x551d00+i))) return 24;
        if(mprotect(m,size,PROT_READ|PROT_WRITE)) return 25;
    }
    if(check(m+size,0,0)) return 26;
    if(munmap(m,size*2)) return 27;
    return 0;
}
#endif
int main(void) {
#ifdef __APPLE__
    int rc=guard();
    if(rc) return rc;
#endif
    return run();
}
