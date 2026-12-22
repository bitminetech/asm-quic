import Proofs.QuicSendVNX86Rep
namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.SendVN.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}


variable {pc n : Nat} {src : Val} {xs : List UInt8}

def localLog (base src dst : Val) (pc n : Nat) :=
  testLog base pc ++ ([⟨offset base (pc+47),3,[]⟩] ++
    (repLog base src dst (pc+50) n ++ [⟨offset base (pc+52),3,[]⟩]))

theorem local231 (e : Entry os base s) (h : At base s t 231 (changed s))
    (g : Range s src (64+k) n) (dst : t.regs.rdi = offset (data s).slot (64+k))
    (sr : t.regs.rsi = src) (amt : t.regs.rdx = BitVec.ofNat 64 n)
    (al : ¬ alignedPair (offset (data s).slot (64+k)) src)
    (part : Payload s t.mem k xs) :
    ∃ u, Path base t (localLog base src (offset (data s).slot (64+k)) 231 n) u ∧
      At base s u 286 (changed s) ∧ u.regs.rax = offset (offset (data s).slot (64+k)) n ∧
      Payload s u.mem (k+n) (xs ++ collect s.mem.read src n) := by
  obtain ⟨v,p,test⟩ := unaligned231 e h (by rw [dst,sr];exact al)
  have r := test.atSite
  have q := single278 (s:=v) (r.ready.stable.code e) r.pc r.live
  have site : At base s (op278 v) 281 (changed s) := by
    refine ⟨?_,r.live,r.df,r.sp,r.bp,r.event,r.size,r.scratch,r.node,r.ready⟩
    change v.rip+3 = _
    rw [r.pc];exact plus _ _ 3
  have same : Payload s (op278 v).mem k xs := by
    change Payload s v.mem k xs
    rw [test.same];exact part
  obtain ⟨w,f,out,finish,bytes⟩ := moveAll e (.inl rfl) g site
    (test.src.trans sr) (test.dst.trans dst) (test.count.trans amt) same
  have last := single283 (s:=w) (out.ready.stable.code e) out.pc out.live
  refine ⟨_,p.trans (q.trans (f.trans last)),⟨?_,out.live,out.df,out.sp,out.bp,out.event,out.size,
    out.scratch,out.node,out.ready⟩,finish,bytes⟩
  change w.rip+3 = _
  rw [out.pc];exact plus _ _ 3

theorem local300 (e : Entry os base s) (h : At base s t 300 (changed s))
    (g : Range s src (64+k) n) (dst : t.regs.rdi = offset (data s).slot (64+k))
    (sr : t.regs.rsi = src) (amt : t.regs.rdx = BitVec.ofNat 64 n)
    (al : ¬ alignedPair (offset (data s).slot (64+k)) src)
    (part : Payload s t.mem k xs) :
    ∃ u, Path base t (localLog base src (offset (data s).slot (64+k)) 300 n) u ∧
      At base s u 355 (changed s) ∧ u.regs.rax = offset (offset (data s).slot (64+k)) n ∧
      Payload s u.mem (k+n) (xs ++ collect s.mem.read src n) := by
  obtain ⟨v,p,test⟩ := unaligned300 e h (by rw [dst,sr];exact al)
  have r := test.atSite
  have q := single347 (s:=v) (r.ready.stable.code e) r.pc r.live
  have site : At base s (op347 v) 350 (changed s) := by
    refine ⟨?_,r.live,r.df,r.sp,r.bp,r.event,r.size,r.scratch,r.node,r.ready⟩
    change v.rip+3 = _
    rw [r.pc];exact plus _ _ 3
  have same : Payload s (op347 v).mem k xs := by
    change Payload s v.mem k xs
    rw [test.same];exact part
  obtain ⟨w,f,out,finish,bytes⟩ := moveAll e (.inr rfl) g site
    (test.src.trans sr) (test.dst.trans dst) (test.count.trans amt) same
  have last := single352 (s:=w) (out.ready.stable.code e) out.pc out.live
  refine ⟨_,p.trans (q.trans (f.trans last)),⟨?_,out.live,out.df,out.sp,out.bp,out.event,out.size,
    out.scratch,out.node,out.ready⟩,finish,bytes⟩
  change w.rip+3 = _
  rw [out.pc];exact plus _ _ 3


def sizeLog (base dst hdr : Val) : List Event :=
  [⟨base+286,4,[(.read,hdr+8,8)]⟩,⟨base+290,2,[(.write,dst,1)]⟩,
   ⟨base+292,4,[]⟩,⟨base+296,4,[(.read,hdr,8)]⟩]

theorem destSize (e : Entry os base s) (h : At base s t 286 (changed s))
    (ptr : t.regs.rax = offset (offset (data s).slot 70) (data s).s)
    (part : Payload s t.mem (6+(data s).s) (withSource (data s) s.mem.read (nonce s))) :
    ∃ u, Path base t (sizeLog base (offset (data s).slot (70+(data s).s)) s.regs.rdi) u ∧
      At base s u 300 (changed s) ∧ u.regs.rdi = offset (data s).slot (71+(data s).s) ∧
      u.regs.rsi = (data s).dcid ∧ u.regs.rdx = BitVec.ofNat 64 (data s).d ∧
      Payload s u.mem (7+(data s).s) (withSize (data s) s.mem.read (nonce s)) := by
  rw [plus] at ptr
  let z286 := t
  have pc286 : z286.rip = base+286 := h.pc
  have code := h.ready.stable.code e
  have p286 := single286 (s:=z286) code pc286 h.live
  let z290 := op286 z286
  have pc290 : z290.rip = base+290 := by
    change z286.rip+4 = _
    rw [pc286,BitVec.add_assoc];rfl
  have size : z290.regs.rdx = BitVec.ofNat 64 (data s).d := by
    change t.mem.readSize .q (t.regs.rbp+8) = _
    rw [h.bp]
    refine (h.ready.stable.header e (i:=8) (by decide)).trans ?_
    simp [data,layout,offset]
  have p290 := single290 (s:=z290) code pc290 h.live
  let z292 := op290 z290
  have pc292 : z292.rip = base+292 := by
    change z290.rip+2 = _
    rw [pc290,BitVec.add_assoc];rfl
  have full : Ready s z292.mem (changed s) ∧
      Payload s z292.mem (7+(data s).s) (withSize (data s) s.mem.read (nonce s)) := by
    change Ready s (t.mem.writeSize .b t.regs.rax (z290.regs.rdx &&& 255#64)) _ ∧
      Payload s (t.mem.writeSize .b t.regs.rax (z290.regs.rdx &&& 255#64)) _ _
    rw [ptr,size]
    have q := h.ready.emitByte e part (by unfold packetSize;omega)
      (BitVec.ofNat 64 (data s).d &&& 255#64)
    dsimp only at q
    rw [truncated,← Nat.add_assoc 64 6,show 6+(data s).s+1 = 7+(data s).s by omega] at q
    exact q
  have code2 := full.1.stable.code e
  have p292 := single292 (s:=z292) code2 pc292 h.live
  let z296 := op292 z292
  have pc296 : z296.rip = base+296 := by
    change z292.rip+4 = _
    rw [pc292,BitVec.add_assoc];rfl
  have p296 := single296 (s:=z296) code2 pc296 h.live
  let z300 := op296 z296
  have pc300 : z300.rip = base+300 := by
    change z296.rip+4 = _
    rw [pc296,BitVec.add_assoc];rfl
  have path := p286.trans (p290.trans (p292.trans (p296)))
  have trace : Path base t (sizeLog base (offset (data s).slot (70+(data s).s)) s.regs.rdi) z300 := by
    rw [← ptr,← h.bp];exact path
  refine ⟨_,trace,⟨pc300,h.live,h.df,h.sp,h.bp,h.event,h.size,h.scratch,h.node,full.1⟩,?_,?_,size,full.2⟩
  · change t.regs.rax+1 = _
    rw [ptr,show 71+(data s).s = 70+(data s).s+1 by omega]
    exact plus _ _ 1
  · change z292.mem.readSize .q t.regs.rbp = _
    rw [h.bp]
    simpa [offset,pointers,data,layout] using full.1.stable.header e (i:=0) (by decide)

#print axioms destSize
end Quic.SendVN.X86_64
