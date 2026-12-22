import Proofs.QuicSendVNARM64Local
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

def requestLog (base sp : Address) (p : Pointers) : List Event :=
  [⟨base+32,4,[(.read,p.header+8,8)]⟩,
    ⟨base+36,4,[(.read,p.header+24,8)]⟩,
    ⟨base+40,4,[]⟩,
    ⟨base+44,4,[]⟩,
    ⟨base+48,4,[]⟩,
    ⟨base+52,4,[]⟩,
    ⟨base+56,4,[]⟩,
    ⟨base+60,4,[]⟩,
    ⟨base+64,4,[(.write,sp+112,16)]⟩,
    ⟨base+68,4,[(.read,p.scratch+8,8)]⟩,
    ⟨base+72,4,[]⟩,
    ⟨base+76,4,[]⟩,
    ⟨base+80,4,[]⟩]

structure Prepared (base : Address) (s t : State) : Prop where
  pc : t.pc = actionPC base
  live : t.status = .Running
  sp : t.sp = stack s
  header : reg t 20 = reg s 0
  size : reg t 21 = BitVec.ofNat 64 (packetSize (data s).d (data s).s)
  event : reg t 23 = reg s 23
  scratch : reg t 28 = reg s 28
  node : reg t 27 = reg s 27
  list : reg t 0 = (data s).actions
  src : reg t 1 = stack s+112
  dst : reg t 2 = stack s+128
  localMem : Local s t.mem
  ret : reg t 30 = base+84
  kind : t.mem.read64 (stack s+112) = 1
  amount : t.mem.read64 (stack s+120) = BitVec.ofNat 64 (actionSize (data s).d (data s).s)

theorem following (m : Memory) (a x y : Address) :
    ((m.write64 a x).write64 (a+8) y).read64 a = x := by
  have h := slot_read_after_other_write (m.write64 a x) a 0 1 y (by decide) (by decide) (by decide)
  simpa [slot,word_roundtrip] using h

theorem requestPath (e : Entry os base s) :
    ∃ u, Path base s (prefixLog base s.sp ++ requestLog base (stack s) (pointers s)) u ∧ Prepared base s u := by
  let z8 := start base s
  have pc8 : z8.pc = base+32 := by
    change base+28+4 = _
    rw [BitVec.add_assoc];rfl
  have l := initial e
  have p8 := one (s:=z8) (k:=8) (l.stable.code e) (by decide) pc8 e.live dec8
    (op8_eq _ _ (l.stable.keep.readable _ _ (e.headerRead 8 8 (by decide))))
  let z9 := op8 z8
  have pc9 : z9.pc = base+36 := by
    change z8.pc+4 = _
    rw [pc8,BitVec.add_assoc];rfl
  have p9 := one (s:=z9) (k:=9) (l.stable.code e) (by decide) pc9 e.live dec9
    (op9_eq _ _ (l.stable.keep.readable _ _ (e.headerRead 24 8 (by decide))))
  let z10 := op9 z9
  have pc10 : z10.pc = base+40 := by
    change z9.pc+4 = _
    rw [pc9,BitVec.add_assoc];rfl
  have p10 := one (s:=z10) (k:=10) (l.stable.code e) (by decide) pc10 e.live dec10
    (op10_eq _ _)
  let z11 := op10 z10
  have pc11 : z11.pc = base+44 := by
    change z10.pc+4 = _
    rw [pc10,BitVec.add_assoc];rfl
  have p11 := one (s:=z11) (k:=11) (l.stable.code e) (by decide) pc11 e.live dec11
    (op11_eq _ _)
  let z12 := op11 z11
  have pc12 : z12.pc = base+48 := by
    change z11.pc+4 = _
    rw [pc11,BitVec.add_assoc];rfl
  have p12 := one (s:=z12) (k:=12) (l.stable.code e) (by decide) pc12 e.live dec12
    (op12_eq _ _)
  let z13 := op12 z12
  have pc13 : z13.pc = base+52 := by
    change z12.pc+4 = _
    rw [pc12,BitVec.add_assoc];rfl
  have p13 := one (s:=z13) (k:=13) (l.stable.code e) (by decide) pc13 e.live dec13
    (op13_eq _ _)
  let z14 := op13 z13
  have pc14 : z14.pc = base+56 := by
    change z13.pc+4 = _
    rw [pc13,BitVec.add_assoc];rfl
  have p14 := one (s:=z14) (k:=14) (l.stable.code e) (by decide) pc14 e.live dec14
    (op14_eq _ _)
  let z15 := op14 z14
  have pc15 : z15.pc = base+60 := by
    change z14.pc+4 = _
    rw [pc14,BitVec.add_assoc];rfl
  have p15 := one (s:=z15) (k:=15) (l.stable.code e) (by decide) pc15 e.live dec15
    (op15_eq _ _)
  let z16 := op15 z15
  have pc16 : z16.pc = base+64 := by
    change z15.pc+4 = _
    rw [pc15,BitVec.add_assoc];rfl
  have left : z16.mem.canWrite (reg z16 9) 8 = true := savedGrant e 6 (j:=14) (by decide)
  have right : z16.mem.canWrite (reg z16 9+8) 8 = true := by
    change (saves s 6).canWrite (stack s+112+8) 8 = true
    rw [BitVec.add_assoc]
    exact savedGrant e 6 (j:=15) (by decide)
  have p16 := one (s:=z16) (k:=16) (l.stable.code e) (by decide) pc16 e.live dec16
    (op16_eq _ _ left right)
  let z17 := op16 z16
  have pc17 : z17.pc = base+68 := by
    change z16.pc+4 = _
    rw [pc16,BitVec.add_assoc];rfl
  have size : reg z17 21 = BitVec.ofNat 64 (packetSize (data s).d (data s).s) := by
    change (saves s 6).read64 (offset (reg s 0) 8) + (saves s 6).read64 (offset (reg s 0) 24) + 11 = _
    rw [l.header e 8 (by decide),l.header e 24 (by decide)]
    exact packetWord _ _
  have amount : reg z16 1 = BitVec.ofNat 64 (actionSize (data s).d (data s).s) := by
    change ((saves s 6).read64 (offset (reg s 0) 8) + (saves s 6).read64 (offset (reg s 0) 24) + 11 + 71) &&& (-8) = _
    rw [l.header e 8 (by decide),l.header e 24 (by decide)]
    exact sizeWord _ _
  have m2 : z17.mem = ((saves s 6).write64 (stack s+112) 1).write64 (stack s+120)
      (BitVec.ofNat 64 (actionSize (data s).d (data s).s)) := by
    change ((saves s 6).write64 (stack s+112) 1).write64 (stack s+112+8) (reg z16 1) = _
    rw [BitVec.add_assoc,amount];rfl
  have l2 : Local s z17.mem := by
    rw [m2]
    exact (l.write e (i:=112) (by decide) (by decide) _).write e (i:=120) (by decide) (by decide) _
  have p17 := one (s:=z17) (k:=17) (l2.stable.code e) (by decide) pc17 e.live dec17
    (op17_eq _ _ (l2.stable.keep.readable _ _ (e.scratchRead 8 8 (by decide))))
  let z18 := op17 z17
  have pc18 : z18.pc = base+72 := by
    change z17.pc+4 = _
    rw [pc17,BitVec.add_assoc];rfl
  have p18 := one (s:=z18) (k:=18) (l2.stable.code e) (by decide) pc18 e.live dec18
    (op18_eq _ _)
  let z19 := op18 z18
  have pc19 : z19.pc = base+76 := by
    change z18.pc+4 = _
    rw [pc18,BitVec.add_assoc];rfl
  have p19 := one (s:=z19) (k:=19) (l2.stable.code e) (by decide) pc19 e.live dec19
    (op19_eq _ _)
  let z20 := op19 z19
  have pc20 : z20.pc = base+80 := by
    change z19.pc+4 = _
    rw [pc19,BitVec.add_assoc];rfl
  have p20 := one (s:=z20) (k:=20) (l2.stable.code e) (by decide) pc20 e.live dec20
    (op20_eq _ _)
  let z21 := op20 z20
  refine ⟨z21,(prefixPath e).trans (p8.trans (p9.trans (p10.trans (p11.trans (p12.trans (p13.trans (p14.trans (p15.trans (p16.trans (p17.trans (p18.trans (p19.trans (p20))))))))))))),?_,e.live,rfl,rfl,size,rfl,rfl,rfl,
    l2.actions e,rfl,?_,l2,?_,?_,?_⟩
  · change z20.pc+(-53648) = _
    rw [pc20,BitVec.add_assoc,actionPC,BitVec.sub_eq_add_neg];rfl
  · change stack s+112+16 = _
    rw [BitVec.add_assoc];rfl
  · change z20.pc+4 = _
    rw [pc20,BitVec.add_assoc];rfl
  · change z17.mem.read64 _ = _
    rw [m2,show stack s+120 = stack s+112+8 by bv_omega,following]
  · change z17.mem.read64 _ = _
    rw [m2,word_roundtrip]

end Quic.SendVN.ARM64
