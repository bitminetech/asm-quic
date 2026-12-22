import Proofs.QuicFinishedMacARM64Local

namespace Quic.FinishedMac.ARM64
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


structure Headers (s : State) (m : Memory) : Prop where
  salt : Header m.read64 (spot s 1408)
  ikm : Header m.read64 (spot s 1464)

theorem Headers.keep (e : Entry os base s) (h : Headers s m)
    (d : Changed s i n m l) (lo : i < 1792)
    (first : i+n ≤ 1408 ∨ 1432 ≤ i) (second : i+n ≤ 1464 ∨ 1488 ≤ i) : Headers s l :=
  ⟨headerKept e d lo (by decide) first h.salt,headerKept e d lo (by decide) second h.ikm⟩

def initLog (base : Address) (s : State) :=
  prefixLog base s.sp ++
  [⟨base+32,4,[]⟩,
   ⟨base+36,4,[]⟩,
   ⟨base+40,4,[]⟩,
   ⟨base+44,4,[(.write,work s+16,8)]⟩,
   ⟨base+48,4,[]⟩,
   ⟨base+52,4,[]⟩,
   ⟨base+56,4,[]⟩,
   ⟨base+60,4,[]⟩,
   ⟨base+64,4,[(.write,work s,8)]⟩,
   ⟨base+68,4,[]⟩,
   ⟨base+72,4,[(.write,work s+8,8)]⟩,
   ⟨base+76,4,[(.write,work s+72,8)]⟩,
   ⟨base+80,4,[]⟩,
   ⟨base+84,4,[]⟩,
   ⟨base+88,4,[]⟩,
   ⟨base+92,4,[]⟩,
   ⟨base+96,4,[(.write,work s+56,8)]⟩,
   ⟨base+100,4,[]⟩,
   ⟨base+104,4,[(.write,work s+64,8)]⟩]

theorem initHeaders (e : Entry os base s) :
    ∃ t, Path (win os) base s (initLog base s) t ∧ At base s t 108 ∧ Headers s t.mem := by
  let z8 := start base s
  have pc8 : z8.pc = base+32 := by
    change base+28+4 = _
    rw [BitVec.add_assoc];rfl
  have sp : z8.sp = work s := by
    change s.sp-112-272 = _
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
  have sp11 : z11.sp = work s := sp
  have a11 : z11.sp+16 = spot s 1424 := by
    rw [sp11];exact workAdd s 16
  have g11 : z11.mem.canWrite (z11.sp+16) 8 = true := by
    rw [a11];exact f8.permit e (by decide)
  have p11 := one (s:=z11) (k:=11) (f8.code e) (by decide) pc11 e.live (dec11 (win os))
    (op11_eq _ z11 (workAlign e sp11) g11)
  change Path (win os) base z11 [⟨base+44,4,[(.write,z11.sp+16,8)]⟩] _ at p11
  rw [sp11] at p11
  let z12 := op11 z11
  have pc12 : z12.pc = base+48 := by
    change z11.pc+4 = _
    rw [pc11,BitVec.add_assoc];rfl
  have mem12 : z12.mem = z8.mem.write64 (spot s 1424) (32) := by
    rw [← a11];rfl
  have d12 : Changed s 1424 8 z8.mem z12.mem := by
    rw [mem12];exact stored e _ _ (by decide)
  have f12 : Local s z12.mem := f8.next e d12 (by decide) (by decide) (by decide)
  have p12 := one (s:=z12) (k:=12) (f12.code e) (by decide) pc12 e.live (dec12 (win os))
    (op12_eq _ z12)
  let z13 := op12 z12
  have pc13 : z13.pc = base+52 := by
    change z12.pc+4 = _
    rw [pc12,BitVec.add_assoc];rfl
  have p13 := one (s:=z13) (k:=13) (f12.code e) (by decide) pc13 e.live (dec13 (win os))
    (op13_eq _ z13)
  let z14 := op13 z13
  have pc14 : z14.pc = base+56 := by
    change z13.pc+4 = _
    rw [pc13,BitVec.add_assoc];rfl
  have p14 := one (s:=z14) (k:=14) (f12.code e) (by decide) pc14 e.live (dec14 (win os))
    (op14_eq _ z14)
  let z15 := op14 z14
  have pc15 : z15.pc = base+60 := by
    change z14.pc+4 = _
    rw [pc14,BitVec.add_assoc];rfl
  have p15 := one (s:=z15) (k:=15) (f12.code e) (by decide) pc15 e.live (dec15 (win os))
    (op15_eq _ z15)
  let z16 := op15 z15
  have pc16 : z16.pc = base+64 := by
    change z15.pc+4 = _
    rw [pc15,BitVec.add_assoc];rfl
  have sp16 : z16.sp = work s := sp
  have a16 : z16.sp = spot s 1408 := by
    rw [sp16];exact workSpot s
  have g16 : z16.mem.canWrite (z16.sp) 8 = true := by
    rw [a16];exact f12.permit e (by decide)
  have p16 := one (s:=z16) (k:=16) (f12.code e) (by decide) pc16 e.live (dec16 (win os))
    (op16_eq _ z16 (workAlign e sp16) g16)
  change Path (win os) base z16 [⟨base+64,4,[(.write,z16.sp,8)]⟩] _ at p16
  rw [sp16] at p16
  let z17 := op16 z16
  have pc17 : z17.pc = base+68 := by
    change z16.pc+4 = _
    rw [pc16,BitVec.add_assoc];rfl
  have mem17 : z17.mem = z12.mem.write64 (spot s 1408) (56) := by
    have value : reg z16 17 = 56 := by
      simp (config := {decide := true}) [State.readReg64,z16,z15,z14,z13,op15,op14,op13,op12,reg,Quic.HeapFree.ARM64.reg,RegFile.read,RegFile.write]
    change z16.mem.write64 (z16.sp) ((reg z16 17).setWidth 64) = _
    rw [a16,value];rfl
  have d17 : Changed s 1408 8 z12.mem z17.mem := by
    rw [mem17];exact stored e _ _ (by decide)
  have f17 : Local s z17.mem := f12.next e d17 (by decide) (by decide) (by decide)
  have p17 := one (s:=z17) (k:=17) (f17.code e) (by decide) pc17 e.live (dec17 (win os))
    (op17_eq _ z17)
  let z18 := op17 z17
  have pc18 : z18.pc = base+72 := by
    change z17.pc+4 = _
    rw [pc17,BitVec.add_assoc];rfl
  have sp18 : z18.sp = work s := sp
  have a18 : z18.sp+8 = spot s 1416 := by
    rw [sp18];exact workAdd s 8
  have g18 : z18.mem.canWrite (z18.sp+8) 8 = true := by
    rw [a18];exact f17.permit e (by decide)
  have p18 := one (s:=z18) (k:=18) (f17.code e) (by decide) pc18 e.live (dec18 (win os))
    (op18_eq _ z18 (workAlign e sp18) g18)
  change Path (win os) base z18 [⟨base+72,4,[(.write,z18.sp+8,8)]⟩] _ at p18
  rw [sp18] at p18
  let z19 := op18 z18
  have pc19 : z19.pc = base+76 := by
    change z18.pc+4 = _
    rw [pc18,BitVec.add_assoc];rfl
  have mem19 : z19.mem = z17.mem.write64 (spot s 1416) (24) := by
    rw [← a18];rfl
  have d19 : Changed s 1416 8 z17.mem z19.mem := by
    rw [mem19];exact stored e _ _ (by decide)
  have f19 : Local s z19.mem := f17.next e d19 (by decide) (by decide) (by decide)
  have sp19 : z19.sp = work s := sp
  have a19 : z19.sp+72 = spot s 1480 := by
    rw [sp19];exact workAdd s 72
  have g19 : z19.mem.canWrite (z19.sp+72) 8 = true := by
    rw [a19];exact f19.permit e (by decide)
  have p19 := one (s:=z19) (k:=19) (f19.code e) (by decide) pc19 e.live (dec19 (win os))
    (op19_eq _ z19 (workAlign e sp19) g19)
  change Path (win os) base z19 [⟨base+76,4,[(.write,z19.sp+72,8)]⟩] _ at p19
  rw [sp19] at p19
  let z20 := op19 z19
  have pc20 : z20.pc = base+80 := by
    change z19.pc+4 = _
    rw [pc19,BitVec.add_assoc];rfl
  have mem20 : z20.mem = z19.mem.write64 (spot s 1480) (32) := by
    rw [← a19];rfl
  have d20 : Changed s 1480 8 z19.mem z20.mem := by
    rw [mem20];exact stored e _ _ (by decide)
  have f20 : Local s z20.mem := f19.next e d20 (by decide) (by decide) (by decide)
  have p20 := one (s:=z20) (k:=20) (f20.code e) (by decide) pc20 e.live (dec20 (win os))
    (op20_eq _ z20)
  let z21 := op20 z20
  have pc21 : z21.pc = base+84 := by
    change z20.pc+4 = _
    rw [pc20,BitVec.add_assoc];rfl
  have p21 := one (s:=z21) (k:=21) (f20.code e) (by decide) pc21 e.live (dec21 (win os))
    (op21_eq _ z21)
  let z22 := op21 z21
  have pc22 : z22.pc = base+88 := by
    change z21.pc+4 = _
    rw [pc21,BitVec.add_assoc];rfl
  have p22 := one (s:=z22) (k:=22) (f20.code e) (by decide) pc22 e.live (dec22 (win os))
    (op22_eq _ z22)
  let z23 := op22 z22
  have pc23 : z23.pc = base+92 := by
    change z22.pc+4 = _
    rw [pc22,BitVec.add_assoc];rfl
  have p23 := one (s:=z23) (k:=23) (f20.code e) (by decide) pc23 e.live (dec23 (win os))
    (op23_eq _ z23)
  let z24 := op23 z23
  have pc24 : z24.pc = base+96 := by
    change z23.pc+4 = _
    rw [pc23,BitVec.add_assoc];rfl
  have sp24 : z24.sp = work s := sp
  have a24 : z24.sp+56 = spot s 1464 := by
    rw [sp24];exact workAdd s 56
  have g24 : z24.mem.canWrite (z24.sp+56) 8 = true := by
    rw [a24];exact f20.permit e (by decide)
  have p24 := one (s:=z24) (k:=24) (f20.code e) (by decide) pc24 e.live (dec24 (win os))
    (op24_eq _ z24 (workAlign e sp24) g24)
  change Path (win os) base z24 [⟨base+96,4,[(.write,z24.sp+56,8)]⟩] _ at p24
  rw [sp24] at p24
  let z25 := op24 z24
  have pc25 : z25.pc = base+100 := by
    change z24.pc+4 = _
    rw [pc24,BitVec.add_assoc];rfl
  have mem25 : z25.mem = z20.mem.write64 (spot s 1464) (56) := by
    have value : reg z24 17 = 56 := by
      simp (config := {decide := true}) [State.readReg64,z24,z23,z22,z21,op23,op22,op21,op20,reg,Quic.HeapFree.ARM64.reg,RegFile.read,RegFile.write]
    change z24.mem.write64 (z24.sp+56) ((reg z24 17).setWidth 64) = _
    rw [a24,value];rfl
  have d25 : Changed s 1464 8 z20.mem z25.mem := by
    rw [mem25];exact stored e _ _ (by decide)
  have f25 : Local s z25.mem := f20.next e d25 (by decide) (by decide) (by decide)
  have p25 := one (s:=z25) (k:=25) (f25.code e) (by decide) pc25 e.live (dec25 (win os))
    (op25_eq _ z25)
  let z26 := op25 z25
  have pc26 : z26.pc = base+104 := by
    change z25.pc+4 = _
    rw [pc25,BitVec.add_assoc];rfl
  have sp26 : z26.sp = work s := sp
  have a26 : z26.sp+64 = spot s 1472 := by
    rw [sp26];exact workAdd s 64
  have g26 : z26.mem.canWrite (z26.sp+64) 8 = true := by
    rw [a26];exact f25.permit e (by decide)
  have p26 := one (s:=z26) (k:=26) (f25.code e) (by decide) pc26 e.live (dec26 (win os))
    (op26_eq _ z26 (workAlign e sp26) g26)
  change Path (win os) base z26 [⟨base+104,4,[(.write,z26.sp+64,8)]⟩] _ at p26
  rw [sp26] at p26
  let z27 := op26 z26
  have pc27 : z27.pc = base+108 := by
    change z26.pc+4 = _
    rw [pc26,BitVec.add_assoc];rfl
  have mem27 : z27.mem = z25.mem.write64 (spot s 1472) (24) := by
    rw [← a26];rfl
  have d27 : Changed s 1472 8 z25.mem z27.mem := by
    rw [mem27];exact stored e _ _ (by decide)
  have f27 : Local s z27.mem := f25.next e d27 (by decide) (by decide) (by decide)
  refine ⟨z27,(prefixPath e).trans (p8.trans (p9.trans (p10.trans (p11.trans (p12.trans (p13.trans (p14.trans (p15.trans (p16.trans (p17.trans (p18.trans (p19.trans (p20.trans (p21.trans (p22.trans (p23.trans (p24.trans (p25.trans (p26))))))))))))))))))),
    ⟨pc27,e.live,sp,rfl,rfl,rfl,f27⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · change z27.mem.read64 (spot s 1408) = _
    rw [wordKept e d27 (by decide) (by decide) (by decide)]
    rw [wordKept e d25 (by decide) (by decide) (by decide)]
    rw [wordKept e d20 (by decide) (by decide) (by decide)]
    rw [wordKept e d19 (by decide) (by decide) (by decide)]
    rw [mem17,word_roundtrip]
  · rw [show spot s 1408 + 8 = spot s 1416 by unfold spot atByte; rw [BitVec.add_assoc];rfl]
    rw [wordKept e d27 (by decide) (by decide) (by decide)]
    rw [wordKept e d25 (by decide) (by decide) (by decide)]
    rw [wordKept e d20 (by decide) (by decide) (by decide)]
    rw [mem19,word_roundtrip]
  · rw [show spot s 1408 + 16 = spot s 1424 by unfold spot atByte; rw [BitVec.add_assoc];rfl]
    rw [wordKept e d27 (by decide) (by decide) (by decide)]
    rw [wordKept e d25 (by decide) (by decide) (by decide)]
    rw [wordKept e d20 (by decide) (by decide) (by decide)]
    rw [wordKept e d19 (by decide) (by decide) (by decide)]
    rw [wordKept e d17 (by decide) (by decide) (by decide)]
    rw [mem12,word_roundtrip]
  · change z27.mem.read64 (spot s 1464) = _
    rw [wordKept e d27 (by decide) (by decide) (by decide)]
    rw [mem25,word_roundtrip]
  · rw [show spot s 1464 + 8 = spot s 1472 by unfold spot atByte; rw [BitVec.add_assoc];rfl]
    rw [mem27,word_roundtrip]
  · rw [show spot s 1464 + 16 = spot s 1480 by unfold spot atByte; rw [BitVec.add_assoc];rfl]
    rw [wordKept e d27 (by decide) (by decide) (by decide)]
    rw [wordKept e d25 (by decide) (by decide) (by decide)]
    rw [mem20,word_roundtrip]

end Quic.FinishedMac.ARM64
