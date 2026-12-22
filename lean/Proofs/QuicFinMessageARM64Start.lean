import Proofs.QuicFinMessageARM64Bytes

namespace Quic.FinMessage.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta Header inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


variable {delta : Address}

structure Launch (base : Address) (s t : State) : Prop where
  pc : t.pc = macPC base
  live : t.status = .Running
  sp : t.sp = stack s
  tlsPtr : reg t 20 = tls s
  dst : reg t 21 = reg s 0
  secret : reg t 0 = reg s 1
  output : reg t 1 = reg s 0+4
  link : reg t 30 = base+68
  stable : Stable s t.mem
  mem : t.mem = marked s

def front (base : Address) (s : State) := prefixLog base s.sp ++
  [⟨base+32,4,[]⟩,⟨base+36,4,[(.write,reg s 0,1)]⟩,
   ⟨base+40,4,[(.write,reg s 0+1,1)]⟩,⟨base+44,4,[(.write,reg s 0+2,1)]⟩,
   ⟨base+48,4,[]⟩,⟨base+52,4,[(.write,reg s 0+3,1)]⟩,
   ⟨base+56,4,[]⟩,⟨base+60,4,[]⟩,⟨base+64,4,[]⟩]

theorem launch (e : Entry os base s) :
    ∃ t, Path base s (front base s) t ∧ Launch base s t := by
  let z8 := start base s
  have pc8 : z8.pc = base+32 := by
    change base+28+4 = _
    rw [BitVec.add_assoc];rfl
  have h8 : Stable s z8.mem := ⟨(prefixPath e).keeps,fun _ _ => rfl⟩
  have p8 := one (s:=z8) (k:=8) (h8.code e) (by decide) pc8 e.live dec8
    (op8_eq _ z8)
  let z9 := op8 z8
  have pc9 : z9.pc = base+36 := by
    change z8.pc+4 = _
    rw [pc8,BitVec.add_assoc];rfl
  have h9 : Stable s z9.mem := h8
  have p9 := one (s:=z9) (k:=9) (h9.code e) (by decide) pc9 e.live dec9
    (op9_eq _ z9 (h9.grant e (i:=0) (by decide)))
  let z10 := op9 z9
  have pc10 : z10.pc = base+40 := by
    change z9.pc+4 = _
    rw [pc9,BitVec.add_assoc];rfl
  have h10 : Stable s z10.mem := h9.byte e 20 (i:=0) (by decide)
  have p10 := one (s:=z10) (k:=10) (h10.code e) (by decide) pc10 e.live dec10
    (op10_eq _ z10 (h10.grant e (i:=1) (by decide)))
  let z11 := op10 z10
  have pc11 : z11.pc = base+44 := by
    change z10.pc+4 = _
    rw [pc10,BitVec.add_assoc];rfl
  have h11 : Stable s z11.mem := h10.byte e 0 (i:=1) (by decide)
  have p11 := one (s:=z11) (k:=11) (h11.code e) (by decide) pc11 e.live dec11
    (op11_eq _ z11 (h11.grant e (i:=2) (by decide)))
  let z12 := op11 z11
  have pc12 : z12.pc = base+48 := by
    change z11.pc+4 = _
    rw [pc11,BitVec.add_assoc];rfl
  have h12 : Stable s z12.mem := h11.byte e 0 (i:=2) (by decide)
  have p12 := one (s:=z12) (k:=12) (h12.code e) (by decide) pc12 e.live dec12
    (op12_eq _ z12)
  let z13 := op12 z12
  have pc13 : z13.pc = base+52 := by
    change z12.pc+4 = _
    rw [pc12,BitVec.add_assoc];rfl
  have h13 : Stable s z13.mem := h12
  have p13 := one (s:=z13) (k:=13) (h13.code e) (by decide) pc13 e.live dec13
    (op13_eq _ z13 (h13.grant e (i:=3) (by decide)))
  let z14 := op13 z13
  have pc14 : z14.pc = base+56 := by
    change z13.pc+4 = _
    rw [pc13,BitVec.add_assoc];rfl
  have h14 : Stable s z14.mem := h13.byte e 32 (i:=3) (by decide)
  have p14 := one (s:=z14) (k:=14) (h14.code e) (by decide) pc14 e.live dec14
    (op14_eq _ z14)
  let z15 := op14 z14
  have pc15 : z15.pc = base+60 := by
    change z14.pc+4 = _
    rw [pc14,BitVec.add_assoc];rfl
  have h15 : Stable s z15.mem := h14
  have p15 := one (s:=z15) (k:=15) (h15.code e) (by decide) pc15 e.live dec15
    (op15_eq _ z15)
  let z16 := op15 z15
  have pc16 : z16.pc = base+64 := by
    change z15.pc+4 = _
    rw [pc15,BitVec.add_assoc];rfl
  have h16 : Stable s z16.mem := h15
  have p16 := one (s:=z16) (k:=16) (h16.code e) (by decide) pc16 e.live dec16
    (op16_eq _ z16)
  let z17 := op16 z16
  refine ⟨z17,(prefixPath e).trans (p8.trans (p9.trans (p10.trans (p11.trans (p12.trans
    (p13.trans (p14.trans (p15.trans p16)))))))),?_,e.live,rfl,rfl,rfl,rfl,rfl,?_,h16,rfl⟩
  · change z16.pc+(-3104) = _
    rw [pc16,BitVec.add_assoc,macPC,BitVec.sub_eq_add_neg];rfl
  · change z16.pc+4 = _
    rw [pc16,BitVec.add_assoc];rfl

#print axioms launch


end Quic.FinMessage.ARM64
