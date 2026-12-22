import Proofs.QuicSendVNARM64RunLoop
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}


variable {src : Address} {pc n : Nat} {xs : List UInt8}

def localLog (base sp src dst : Address) (pc n : Nat) :=
  saveLog base sp pc ++ (testLog base (pc+3) ++ loopLog base sp src dst (pc+10) n)

theorem inlineIDs (e : Entry os base s) (site : pc = 66 ∨ pc = 91)
    (g : Range s src (64+k) n) (source : Readable s.mem src n)
    (h : At base s t (4*pc) (changed s)) (sr : reg t 1 = src)
    (dst : reg t 0 = offset (data s).slot (64+k))
    (size : reg t 2 = BitVec.ofNat 64 n)
    (slot : reg t 22 = (data s).slot) (part : Payload s t.mem k xs)
    (al : ¬ alignedPair (offset (data s).slot (64+k)) src) :
    ∃ u, Path base t (localLog base (stack s) src (offset (data s).slot (64+k)) pc n) u ∧
      At base s u (4*(pc+22)) (changed s) ∧ reg u 0 = offset (offset (data s).slot (64+k)) n ∧
      reg u 22 = (data s).slot ∧ Payload s u.mem (k+n) (xs ++ collect s.mem.read8 src n) := by
  obtain ⟨w,p,save⟩ := saveAt e h (i:=pc) (by omega)
  obtain ⟨v,q,test⟩ := branchAt e save.atSite (i:=pc+3) (by omega) false
    (by rw [save.dst,save.src,dst,sr,decide_eq_false al])
  have atLoop : At base s v (4*(pc+10)) (changed s) := by
    rw [show 4*(pc+10) = 4*(pc+3+2)+20 by omega]
    exact test.atSite
  have bytes : Payload s v.mem k xs := by
    rw [test.same]
    apply part.keep h.ready.slot
    intro a ha
    simp only [Memory.read8,save.same a ha]
  obtain ⟨u,r,out⟩ := runLoop e (pc:=pc+10) (by omega) g source atLoop
    (test.src.trans (save.src.trans sr)) (test.dst.trans (save.dst.trans dst))
    (by rw [test.same,save.count,size]) (test.slot.trans (save.slot.trans slot)) bytes
  exact ⟨u,p.trans (q.trans r),out⟩

def sizeLog (base dst hdr : Address) : List Event :=
  [⟨base+352,4,[(.read,hdr+8,8)]⟩,⟨base+356,4,[(.write,dst,1)]⟩,⟨base+360,4,[(.read,hdr,8)]⟩]

theorem destSize (e : Entry os base s) (h : At base s t 352 (changed s))
    (ptr : reg t 0 = offset (offset (data s).slot 70) (data s).s)
    (slot : reg t 22 = (data s).slot)
    (part : Payload s t.mem (6+(data s).s) (withSource (data s) s.mem.read8 (nonce s))) :
    ∃ u, Path base t (sizeLog base (offset (data s).slot (70+(data s).s)) (reg s 0)) u ∧
      At base s u 364 (changed s) ∧ reg u 0 = offset (data s).slot (71+(data s).s) ∧
      reg u 1 = (data s).dcid ∧ reg u 2 = BitVec.ofNat 64 (data s).d ∧ reg u 22 = (data s).slot ∧
      Payload s u.mem (7+(data s).s) (withSize (data s) s.mem.read8 (nonce s)) := by
  rw [plus] at ptr
  have rd : t.mem.canRead (reg t 20+8) 8 = true := by
    rw [h.header];exact h.ready.stable.keep.readable _ _ (e.headerRead 8 8 (by decide))
  have wr : t.mem.canWrite (reg t 0) 1 = true := by
    have len := h.ready.slot.length
    unfold Layout.bodyEnd packetSize at len
    rw [ptr];exact h.ready.permit e (by omega)
  let z88 := t
  have pc88 : z88.pc = base+352 := h.pc
  have code := h.ready.stable.code e
  have p88 := one (s:=z88) (k:=88) code (by decide) pc88 h.live dec88
    (op88_eq _ _ rd)
  let z89 := op88 z88
  have pc89 : z89.pc = base+356 := by
    change z88.pc+4 = _
    rw [pc88,BitVec.add_assoc];rfl
  have size : reg z89 2 = BitVec.ofNat 64 (data s).d := by
    change (t.mem.read64 (reg t 20+8)).setWidth 64 = _
    rw [h.header,BitVec.setWidth_eq]
    refine (h.ready.stable.header e (i:=8) (by decide)).trans ?_
    simp [data,layout,offset]
  have p89 := one (s:=z89) (k:=89) code (by decide) pc89 h.live dec89
    (op89_eq _ _ wr)
  let z90 := op89 z89
  have pc90 : z90.pc = base+360 := by
    change z89.pc+4 = _
    rw [pc89,BitVec.add_assoc];rfl
  have full : Ready s z90.mem (changed s) ∧
      Payload s z90.mem (7+(data s).s) (withSize (data s) s.mem.read8 (nonce s)) := by
    have mem : z90.mem = t.mem.write8 (reg t 0) ((reg z89 2).setWidth 8) := rfl
    rw [mem,ptr,size]
    have q := h.ready.emitByte e part (by unfold packetSize;omega)
      ((BitVec.ofNat 64 (data s).d).setWidth 8)
    dsimp only at q
    rw [truncated,← Nat.add_assoc 64 6,show 6+(data s).s+1 = 7+(data s).s by omega] at q
    exact q
  have src : z90.mem.canRead (reg t 20) 8 = true := by
    rw [h.header]
    apply full.1.stable.keep.readable
    simpa [offset,pointers] using e.headerRead 0 8 (by decide)
  have p90 := one (s:=z90) (k:=90) (full.1.stable.code e) (by decide) pc90 h.live dec90
    (op90_eq _ _ src)
  let z91 := op90 z90
  have pc91 : z91.pc = base+364 := by
    change z90.pc+4 = _
    rw [pc90,BitVec.add_assoc];rfl
  have path := p88.trans (p89.trans (p90))
  have trace : Path base t (sizeLog base (offset (data s).slot (70+(data s).s)) (reg s 0)) z91 := by
    rw [← ptr,← h.header];exact path
  refine ⟨_,trace,⟨pc91,h.live,h.sp,h.header,h.size,h.event,h.scratch,h.node,full.1⟩,?_,?_,size,slot,full.2⟩
  · change reg t 0+1 = _
    rw [ptr,show 71+(data s).s = 70+(data s).s+1 by omega]
    exact plus _ _ 1
  · change (z90.mem.read64 (reg t 20)).setWidth 64 = _
    rw [h.header,BitVec.setWidth_eq]
    simpa [offset,pointers,data,layout] using full.1.stable.header e (i:=0) (by decide)

#print axioms inlineIDs
#print axioms destSize
end Quic.SendVN.ARM64
