/* Exhaustive one-byte substitutions and DER tag/length pairs. */
typedef unsigned long long word;
typedef unsigned char byte;
extern word quic_cert_alg(const byte*, const word*, word*);
enum { CAP = 144 };
static const byte p256[] = {6,8,42,134,72,206,61,4,3,2};
static const byte ed25519[] = {6,3,43,101,112};
static volatile byte __attribute__((aligned(8))) src[CAP], prior[CAP];
static unsigned cases;

static int check(unsigned start, const byte *id, unsigned size, unsigned count,
                 unsigned at, unsigned change, unsigned pair) {
    for (unsigned j=0; j<CAP; ++j) src[j] = (byte)(97*j + 73*cases + 11);
    for (unsigned j=0; j<size; ++j) src[start+j] = id[j];
    src[start+size] = 5;
    src[start+size+1] = 0;
    if (at < size) src[start+at] = (byte)change;
    if (pair) src[start+1] = (byte)(change >> 8);
    for (unsigned j=0; j<CAP; ++j) prior[j] = src[j];
    word expected = 0;
    if (count == sizeof p256 || count == sizeof ed25519) {
        const byte *want = count == sizeof p256 ? p256 : ed25519;
        expected = count == sizeof p256 ? 1 : 2;
        for (unsigned j=0; j<count; ++j)
            if (prior[start+j] != want[j]) expected = 0;
    }
    ++cases;
    word req[] = {51,count,145}, out[] = {77,~expected,88};
    word status = quic_cert_alg((const byte *)src + start, req+1, out+1);
    if (status) return 1;
    if (req[0]!=51 || req[1]!=count || req[2]!=145) return 2;
    if (out[0]!=77 || out[1]!=expected || out[2]!=88) return 3;
    for (unsigned j=0; j<CAP; ++j)
        if (src[j] != prior[j]) return 4;
    return 0;
}

int run(void) {
    for (unsigned kind=0; kind<2; ++kind) {
        const byte *id = kind ? ed25519 : p256;
        unsigned size = kind ? sizeof ed25519 : sizeof p256;
        for (unsigned start=0; start<128; start+=8) {
            for (unsigned count=0; count<=CAP-start; ++count) {
                int err = check(start,id,size,count,size,0,0);
                if (err) return err;
            }
            for (unsigned at=0; at<size; ++at)
                for (unsigned b=0; b<256; ++b) {
                    int err = check(start,id,size,size,at,b,0);
                    if (err) return err;
                }
        }
        for (unsigned pair=0; pair<65536; ++pair) {
            int err = check((pair>>3)&120,id,size,size,0,pair,1);
            if (err) return err;
        }
    }
    return cases == 195232 ? 0 : 5;
}

#ifdef __APPLE__
int main(void) { return run(); }
#endif
