import Proofs.QuicExpandLabelARM64Transfer

namespace Quic.ExpandLabel.ARM64
open Quic.HkdfExtract
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src dst : Address} {l : Memory}

variable {pc : Nat} {start : State}

structure ArgsSaved (s t : State) : Prop where
  secret : reg t 19 = reg s 0
  label : reg t 20 = reg s 1
  labelLen : reg t 21 = reg s 2
  context : reg t 22 = reg s 3
  contextLen : reg t 23 = reg s 4
  length : reg t 24 = reg s 5
  dst : reg t 25 = reg s 6

theorem ArgsSaved.trans (h : ArgsSaved s t) (p : Held t u) : ArgsSaved s u :=
  ⟨p.r19.trans h.secret,
   p.r20.trans h.label,
   p.r21.trans h.labelLen,
   p.r22.trans h.context,
   p.r23.trans h.contextLen,
   p.r24.trans h.length,
   p.r25.trans h.dst⟩

def initLog (base : Address) (s : State) : List Event :=
  prefixLog base s.sp ++
  [⟨base+32,4,[]⟩,
   ⟨base+36,4,[]⟩,
   ⟨base+40,4,[]⟩,
   ⟨base+44,4,[]⟩,
   ⟨base+48,4,[]⟩,
   ⟨base+52,4,[]⟩,
   ⟨base+56,4,[]⟩,
   ⟨base+60,4,[]⟩,
   ⟨base+64,4,[(.write,work s+16,8)]⟩,
   ⟨base+68,4,[]⟩,
   ⟨base+72,4,[]⟩,
   ⟨base+76,4,[]⟩,
   ⟨base+80,4,[]⟩,
   ⟨base+84,4,[(.write,work s+0,8)]⟩,
   ⟨base+88,4,[]⟩,
   ⟨base+92,4,[(.write,work s+8,8)]⟩]

theorem capacity (s : State) :
    reg (op20 (op19 (op18 (op17 s)))) 17 = 56#64 := by
  simp [op20,op19,op18,op17,reg,Quic.HeapFree.ARM64.reg,State.readReg64,RegFile.read,RegFile.write]

theorem init (e : Entry os base s) :
    ∃ t, Path (win os) base s (initLog base s) t ∧ At base s t 96 ∧ Local s t.mem ∧
      ArgsSaved s t ∧ Header t.mem.read64 (spot s 832) := by
  let z8 := start base s
  have pc8 : z8.pc = base+32 := by
    change base+28+4 = _
    rw [BitVec.add_assoc];rfl
  have sp : z8.sp = work s := by
    change s.sp-112-464 = _
    rw [BitVec.sub_sub];rfl
  have f8 : Local s z8.mem := initial e
  have p8 := one (s:=z8) (k:=8) (f8.code e) (by decide) pc8 e.live (dec8 (win os))
    (op8_eq _ z8)
  let z9 := op8 z8
  have pc9 : z9.pc = base+36 := by
    change z8.pc+4 = _
    rw [pc8,BitVec.add_assoc];rfl
  have p9 := one (s:=z9) (k:=9) (f8.code e) (by decide) pc9 e.live (dec9 (win os))
    (op9_eq _ z9)
  let z10 := op9 z9
  have pc10 : z10.pc = base+40 := by
    change z9.pc+4 = _
    rw [pc9,BitVec.add_assoc];rfl
  have p10 := one (s:=z10) (k:=10) (f8.code e) (by decide) pc10 e.live (dec10 (win os))
    (op10_eq _ z10)
  let z11 := op10 z10
  have pc11 : z11.pc = base+44 := by
    change z10.pc+4 = _
    rw [pc10,BitVec.add_assoc];rfl
  have p11 := one (s:=z11) (k:=11) (f8.code e) (by decide) pc11 e.live (dec11 (win os))
    (op11_eq _ z11)
  let z12 := op11 z11
  have pc12 : z12.pc = base+48 := by
    change z11.pc+4 = _
    rw [pc11,BitVec.add_assoc];rfl
  have p12 := one (s:=z12) (k:=12) (f8.code e) (by decide) pc12 e.live (dec12 (win os))
    (op12_eq _ z12)
  let z13 := op12 z12
  have pc13 : z13.pc = base+52 := by
    change z12.pc+4 = _
    rw [pc12,BitVec.add_assoc];rfl
  have p13 := one (s:=z13) (k:=13) (f8.code e) (by decide) pc13 e.live (dec13 (win os))
    (op13_eq _ z13)
  let z14 := op13 z13
  have pc14 : z14.pc = base+56 := by
    change z13.pc+4 = _
    rw [pc13,BitVec.add_assoc];rfl
  have p14 := one (s:=z14) (k:=14) (f8.code e) (by decide) pc14 e.live (dec14 (win os))
    (op14_eq _ z14)
  let z15 := op14 z14
  have pc15 : z15.pc = base+60 := by
    change z14.pc+4 = _
    rw [pc14,BitVec.add_assoc];rfl
  have p15 := one (s:=z15) (k:=15) (f8.code e) (by decide) pc15 e.live (dec15 (win os))
    (op15_eq _ z15)
  let z16 := op15 z15
  have pc16 : z16.pc = base+64 := by
    change z15.pc+4 = _
    rw [pc15,BitVec.add_assoc];rfl
  have sp16 : z16.sp = work s := sp
  have a16 : z16.sp+16 = spot s 848 := by
    rw [sp16];exact workAdd s 16
  have g16 : z16.mem.canWrite (z16.sp+16) 8 = true := by
    rw [a16];exact f8.permit e (by decide)
  have p16 := one (s:=z16) (k:=16) (f8.code e) (by decide) pc16 e.live (dec16 (win os))
    (op16_eq _ z16 (workAlign e sp16) g16)
  change Path (win os) base z16 [⟨base+64,4,[(.write,z16.sp+16,8)]⟩] _ at p16
  rw [sp16] at p16
  let z17 := op16 z16
  have pc17 : z17.pc = base+68 := by
    change z16.pc+4 = _
    rw [pc16,BitVec.add_assoc];rfl
  have mem17 : z17.mem = z8.mem.write64 (spot s 848) (32) := by
    rw [← a16];rfl
  have d17 : Changed s 848 8 z8.mem z17.mem := by
    rw [mem17];exact stored e _ _ (by decide)
  have f17 : Local s z17.mem := f8.next e d17 (by decide) (by decide) (by decide)
  have p17 := one (s:=z17) (k:=17) (f17.code e) (by decide) pc17 e.live (dec17 (win os))
    (op17_eq _ z17)
  let z18 := op17 z17
  have pc18 : z18.pc = base+72 := by
    change z17.pc+4 = _
    rw [pc17,BitVec.add_assoc];rfl
  have p18 := one (s:=z18) (k:=18) (f17.code e) (by decide) pc18 e.live (dec18 (win os))
    (op18_eq _ z18)
  let z19 := op18 z18
  have pc19 : z19.pc = base+76 := by
    change z18.pc+4 = _
    rw [pc18,BitVec.add_assoc];rfl
  have p19 := one (s:=z19) (k:=19) (f17.code e) (by decide) pc19 e.live (dec19 (win os))
    (op19_eq _ z19)
  let z20 := op19 z19
  have pc20 : z20.pc = base+80 := by
    change z19.pc+4 = _
    rw [pc19,BitVec.add_assoc];rfl
  have p20 := one (s:=z20) (k:=20) (f17.code e) (by decide) pc20 e.live (dec20 (win os))
    (op20_eq _ z20)
  let z21 := op20 z20
  have pc21 : z21.pc = base+84 := by
    change z20.pc+4 = _
    rw [pc20,BitVec.add_assoc];rfl
  have sp21 : z21.sp = work s := sp
  have a21 : z21.sp = spot s 832 := by
    rw [sp21];exact workSpot s
  have g21 : z21.mem.canWrite (z21.sp) 8 = true := by
    rw [a21];exact f17.permit e (by decide)
  have p21 := one (s:=z21) (k:=21) (f17.code e) (by decide) pc21 e.live (dec21 (win os))
    (op21_eq _ z21 (workAlign e sp21) g21)
  change Path (win os) base z21 [⟨base+84,4,[(.write,z21.sp+0,8)]⟩] _ at p21
  rw [sp21] at p21
  let z22 := op21 z21
  have pc22 : z22.pc = base+88 := by
    change z21.pc+4 = _
    rw [pc21,BitVec.add_assoc];rfl
  have mem22 : z22.mem = z17.mem.write64 (spot s 832) (56) := by
    change z17.mem.write64 z21.sp ((reg z21 17).setWidth 64) = _
    have cap : reg z21 17 = 56#64 := capacity z17
    rw [a21,cap];rfl
  have d22 : Changed s 832 8 z17.mem z22.mem := by
    rw [mem22];exact stored e _ _ (by decide)
  have f22 : Local s z22.mem := f17.next e d22 (by decide) (by decide) (by decide)
  have p22 := one (s:=z22) (k:=22) (f22.code e) (by decide) pc22 e.live (dec22 (win os))
    (op22_eq _ z22)
  let z23 := op22 z22
  have pc23 : z23.pc = base+92 := by
    change z22.pc+4 = _
    rw [pc22,BitVec.add_assoc];rfl
  have sp23 : z23.sp = work s := sp
  have a23 : z23.sp+8 = spot s 840 := by
    rw [sp23];exact workAdd s 8
  have g23 : z23.mem.canWrite (z23.sp+8) 8 = true := by
    rw [a23];exact f22.permit e (by decide)
  have p23 := one (s:=z23) (k:=23) (f22.code e) (by decide) pc23 e.live (dec23 (win os))
    (op23_eq _ z23 (workAlign e sp23) g23)
  change Path (win os) base z23 [⟨base+92,4,[(.write,z23.sp+8,8)]⟩] _ at p23
  rw [sp23] at p23
  let z24 := op23 z23
  have pc24 : z24.pc = base+96 := by
    change z23.pc+4 = _
    rw [pc23,BitVec.add_assoc];rfl
  have mem24 : z24.mem = z22.mem.write64 (spot s 840) (24) := by
    rw [← a23];rfl
  have d24 : Changed s 840 8 z22.mem z24.mem := by
    rw [mem24];exact stored e _ _ (by decide)
  have f24 : Local s z24.mem := f22.next e d24 (by decide) (by decide) (by decide)
  refine ⟨z24,(prefixPath e).trans (p8.trans (p9.trans (p10.trans (p11.trans (p12.trans (p13.trans (p14.trans (p15.trans (p16.trans (p17.trans (p18.trans (p19.trans (p20.trans (p21.trans (p22.trans (p23)))))))))))))))),⟨pc24,e.live,sp,f24.stable⟩,f24,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_,?_⟩
  · change z24.mem.read64 (spot s 832) = _
    rw [wordKept e d24 (by decide) (by decide) (by decide),mem22,word_roundtrip]
  · rw [show spot s 832 + 8 = spot s 840 from plus (bottom s) 832 8,mem24,word_roundtrip]
  · rw [show spot s 832 + 16 = spot s 848 from plus (bottom s) 832 16,
      wordKept e d24 (by decide) (by decide) (by decide),
      wordKept e d22 (by decide) (by decide) (by decide),mem17,word_roundtrip]

end Quic.ExpandLabel.ARM64
