import Proofs.QuicHkdfExtractARM64Local

namespace Quic.HkdfExtract.ARM64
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
  salt : Header m.read64 (spot s 816)
  ikm : Header m.read64 (spot s 872)

theorem Headers.keep (e : Entry os base s) (h : Headers s m)
    (d : Changed s i n m l) (lo : i < 1200)
    (first : i+n ≤ 816 ∨ 840 ≤ i) (second : i+n ≤ 872 ∨ 896 ≤ i) : Headers s l :=
  ⟨headerKept e d lo (by decide) first h.salt,headerKept e d lo (by decide) second h.ikm⟩

def initLog (base : Address) (s : State) :=
  prefixLog base s.sp ++
  [⟨base+32,4,[]⟩,
   ⟨base+36,4,[]⟩,
   ⟨base+40,4,[]⟩,
   ⟨base+44,4,[]⟩,
   ⟨base+48,4,[(.write,work s+16,8)]⟩,
   ⟨base+52,4,[]⟩,
   ⟨base+56,4,[]⟩,
   ⟨base+60,4,[]⟩,
   ⟨base+64,4,[]⟩,
   ⟨base+68,4,[(.write,work s+0,8)]⟩,
   ⟨base+72,4,[]⟩,
   ⟨base+76,4,[(.write,work s+8,8)]⟩,
   ⟨base+80,4,[(.write,work s+72,8)]⟩,
   ⟨base+84,4,[]⟩,
   ⟨base+88,4,[]⟩,
   ⟨base+92,4,[]⟩,
   ⟨base+96,4,[]⟩,
   ⟨base+100,4,[(.write,work s+56,8)]⟩,
   ⟨base+104,4,[]⟩,
   ⟨base+108,4,[(.write,work s+64,8)]⟩]

theorem initHeaders (e : Entry os base s) :
    ∃ t, Path (win os) base s (initLog base s) t ∧ At base s t 112 ∧ Headers s t.mem := by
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
  have p11 := one (s:=z11) (k:=11) (f8.code e) (by decide) pc11 e.live (dec11 (win os))
    (op11_eq _ z11)
  let z12 := op11 z11
  have pc12 : z12.pc = base+48 := by
    change z11.pc+4 = _
    rw [pc11,BitVec.add_assoc];rfl
  have sp12 : z12.sp = work s := sp
  have a12 : z12.sp+16 = spot s 832 := by
    rw [sp12];exact workAdd s 16
  have g12 : z12.mem.canWrite (z12.sp+16) 8 = true := by
    rw [a12];exact f8.permit e (by decide)
  have p12 := one (s:=z12) (k:=12) (f8.code e) (by decide) pc12 e.live (dec12 (win os))
    (op12_eq _ z12 (workAlign e sp12) g12)
  change Path (win os) base z12 [⟨base+48,4,[(.write,z12.sp+16,8)]⟩] _ at p12
  rw [sp12] at p12
  let z13 := op12 z12
  have pc13 : z13.pc = base+52 := by
    change z12.pc+4 = _
    rw [pc12,BitVec.add_assoc];rfl
  have mem13 : z13.mem = z8.mem.write64 (spot s 832) (32) := by
    rw [← a12];rfl
  have d13 : Changed s 832 8 z8.mem z13.mem := by
    rw [mem13];exact stored e _ _ (by decide)
  have f13 : Local s z13.mem := f8.next e d13 (by decide) (by decide) (by decide)
  have p13 := one (s:=z13) (k:=13) (f13.code e) (by decide) pc13 e.live (dec13 (win os))
    (op13_eq _ z13)
  let z14 := op13 z13
  have pc14 : z14.pc = base+56 := by
    change z13.pc+4 = _
    rw [pc13,BitVec.add_assoc];rfl
  have p14 := one (s:=z14) (k:=14) (f13.code e) (by decide) pc14 e.live (dec14 (win os))
    (op14_eq _ z14)
  let z15 := op14 z14
  have pc15 : z15.pc = base+60 := by
    change z14.pc+4 = _
    rw [pc14,BitVec.add_assoc];rfl
  have p15 := one (s:=z15) (k:=15) (f13.code e) (by decide) pc15 e.live (dec15 (win os))
    (op15_eq _ z15)
  let z16 := op15 z15
  have pc16 : z16.pc = base+64 := by
    change z15.pc+4 = _
    rw [pc15,BitVec.add_assoc];rfl
  have p16 := one (s:=z16) (k:=16) (f13.code e) (by decide) pc16 e.live (dec16 (win os))
    (op16_eq _ z16)
  let z17 := op16 z16
  have pc17 : z17.pc = base+68 := by
    change z16.pc+4 = _
    rw [pc16,BitVec.add_assoc];rfl
  have sp17 : z17.sp = work s := sp
  have a17 : z17.sp = spot s 816 := by
    rw [sp17];exact workSpot s
  have g17 : z17.mem.canWrite (z17.sp) 8 = true := by
    rw [a17];exact f13.permit e (by decide)
  have p17 := one (s:=z17) (k:=17) (f13.code e) (by decide) pc17 e.live (dec17 (win os))
    (op17_eq _ z17 (workAlign e sp17) g17)
  change Path (win os) base z17 [⟨base+68,4,[(.write,z17.sp+0,8)]⟩] _ at p17
  rw [sp17] at p17
  let z18 := op17 z17
  have pc18 : z18.pc = base+72 := by
    change z17.pc+4 = _
    rw [pc17,BitVec.add_assoc];rfl
  have mem18 : z18.mem = z13.mem.write64 (spot s 816) (56) := by
    have value : reg z17 17 = 56 := by
      simp (config := {decide := true}) [State.readReg64,z17,z16,z15,z14,op16,op15,op14,op13,reg,Quic.HeapFree.ARM64.reg,RegFile.read,RegFile.write]
    change z17.mem.write64 (z17.sp) ((reg z17 17).setWidth 64) = _
    rw [a17,value];rfl
  have d18 : Changed s 816 8 z13.mem z18.mem := by
    rw [mem18];exact stored e _ _ (by decide)
  have f18 : Local s z18.mem := f13.next e d18 (by decide) (by decide) (by decide)
  have p18 := one (s:=z18) (k:=18) (f18.code e) (by decide) pc18 e.live (dec18 (win os))
    (op18_eq _ z18)
  let z19 := op18 z18
  have pc19 : z19.pc = base+76 := by
    change z18.pc+4 = _
    rw [pc18,BitVec.add_assoc];rfl
  have sp19 : z19.sp = work s := sp
  have a19 : z19.sp+8 = spot s 824 := by
    rw [sp19];exact workAdd s 8
  have g19 : z19.mem.canWrite (z19.sp+8) 8 = true := by
    rw [a19];exact f18.permit e (by decide)
  have p19 := one (s:=z19) (k:=19) (f18.code e) (by decide) pc19 e.live (dec19 (win os))
    (op19_eq _ z19 (workAlign e sp19) g19)
  change Path (win os) base z19 [⟨base+76,4,[(.write,z19.sp+8,8)]⟩] _ at p19
  rw [sp19] at p19
  let z20 := op19 z19
  have pc20 : z20.pc = base+80 := by
    change z19.pc+4 = _
    rw [pc19,BitVec.add_assoc];rfl
  have mem20 : z20.mem = z18.mem.write64 (spot s 824) (24) := by
    rw [← a19];rfl
  have d20 : Changed s 824 8 z18.mem z20.mem := by
    rw [mem20];exact stored e _ _ (by decide)
  have f20 : Local s z20.mem := f18.next e d20 (by decide) (by decide) (by decide)
  have sp20 : z20.sp = work s := sp
  have a20 : z20.sp+72 = spot s 888 := by
    rw [sp20];exact workAdd s 72
  have g20 : z20.mem.canWrite (z20.sp+72) 8 = true := by
    rw [a20];exact f20.permit e (by decide)
  have p20 := one (s:=z20) (k:=20) (f20.code e) (by decide) pc20 e.live (dec20 (win os))
    (op20_eq _ z20 (workAlign e sp20) g20)
  change Path (win os) base z20 [⟨base+80,4,[(.write,z20.sp+72,8)]⟩] _ at p20
  rw [sp20] at p20
  let z21 := op20 z20
  have pc21 : z21.pc = base+84 := by
    change z20.pc+4 = _
    rw [pc20,BitVec.add_assoc];rfl
  have mem21 : z21.mem = z20.mem.write64 (spot s 888) (32) := by
    rw [← a20];rfl
  have d21 : Changed s 888 8 z20.mem z21.mem := by
    rw [mem21];exact stored e _ _ (by decide)
  have f21 : Local s z21.mem := f20.next e d21 (by decide) (by decide) (by decide)
  have p21 := one (s:=z21) (k:=21) (f21.code e) (by decide) pc21 e.live (dec21 (win os))
    (op21_eq _ z21)
  let z22 := op21 z21
  have pc22 : z22.pc = base+88 := by
    change z21.pc+4 = _
    rw [pc21,BitVec.add_assoc];rfl
  have p22 := one (s:=z22) (k:=22) (f21.code e) (by decide) pc22 e.live (dec22 (win os))
    (op22_eq _ z22)
  let z23 := op22 z22
  have pc23 : z23.pc = base+92 := by
    change z22.pc+4 = _
    rw [pc22,BitVec.add_assoc];rfl
  have p23 := one (s:=z23) (k:=23) (f21.code e) (by decide) pc23 e.live (dec23 (win os))
    (op23_eq _ z23)
  let z24 := op23 z23
  have pc24 : z24.pc = base+96 := by
    change z23.pc+4 = _
    rw [pc23,BitVec.add_assoc];rfl
  have p24 := one (s:=z24) (k:=24) (f21.code e) (by decide) pc24 e.live (dec24 (win os))
    (op24_eq _ z24)
  let z25 := op24 z24
  have pc25 : z25.pc = base+100 := by
    change z24.pc+4 = _
    rw [pc24,BitVec.add_assoc];rfl
  have sp25 : z25.sp = work s := sp
  have a25 : z25.sp+56 = spot s 872 := by
    rw [sp25];exact workAdd s 56
  have g25 : z25.mem.canWrite (z25.sp+56) 8 = true := by
    rw [a25];exact f21.permit e (by decide)
  have p25 := one (s:=z25) (k:=25) (f21.code e) (by decide) pc25 e.live (dec25 (win os))
    (op25_eq _ z25 (workAlign e sp25) g25)
  change Path (win os) base z25 [⟨base+100,4,[(.write,z25.sp+56,8)]⟩] _ at p25
  rw [sp25] at p25
  let z26 := op25 z25
  have pc26 : z26.pc = base+104 := by
    change z25.pc+4 = _
    rw [pc25,BitVec.add_assoc];rfl
  have mem26 : z26.mem = z21.mem.write64 (spot s 872) (56) := by
    have value : reg z25 17 = 56 := by
      simp (config := {decide := true}) [State.readReg64,z25,z24,z23,z22,op24,op23,op22,op21,reg,Quic.HeapFree.ARM64.reg,RegFile.read,RegFile.write]
    change z25.mem.write64 (z25.sp+56) ((reg z25 17).setWidth 64) = _
    rw [a25,value];rfl
  have d26 : Changed s 872 8 z21.mem z26.mem := by
    rw [mem26];exact stored e _ _ (by decide)
  have f26 : Local s z26.mem := f21.next e d26 (by decide) (by decide) (by decide)
  have p26 := one (s:=z26) (k:=26) (f26.code e) (by decide) pc26 e.live (dec26 (win os))
    (op26_eq _ z26)
  let z27 := op26 z26
  have pc27 : z27.pc = base+108 := by
    change z26.pc+4 = _
    rw [pc26,BitVec.add_assoc];rfl
  have sp27 : z27.sp = work s := sp
  have a27 : z27.sp+64 = spot s 880 := by
    rw [sp27];exact workAdd s 64
  have g27 : z27.mem.canWrite (z27.sp+64) 8 = true := by
    rw [a27];exact f26.permit e (by decide)
  have p27 := one (s:=z27) (k:=27) (f26.code e) (by decide) pc27 e.live (dec27 (win os))
    (op27_eq _ z27 (workAlign e sp27) g27)
  change Path (win os) base z27 [⟨base+108,4,[(.write,z27.sp+64,8)]⟩] _ at p27
  rw [sp27] at p27
  let z28 := op27 z27
  have pc28 : z28.pc = base+112 := by
    change z27.pc+4 = _
    rw [pc27,BitVec.add_assoc];rfl
  have mem28 : z28.mem = z26.mem.write64 (spot s 880) (24) := by
    rw [← a27];rfl
  have d28 : Changed s 880 8 z26.mem z28.mem := by
    rw [mem28];exact stored e _ _ (by decide)
  have f28 : Local s z28.mem := f26.next e d28 (by decide) (by decide) (by decide)
  refine ⟨z28,(prefixPath e).trans (p8.trans (p9.trans (p10.trans (p11.trans (p12.trans (p13.trans (p14.trans (p15.trans (p16.trans (p17.trans (p18.trans (p19.trans (p20.trans (p21.trans (p22.trans (p23.trans (p24.trans (p25.trans (p26.trans (p27)))))))))))))))))))),
    ⟨pc28,e.live,sp,rfl,rfl,rfl,f28⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · change z28.mem.read64 (spot s 816) = _
    rw [wordKept e d28 (by decide) (by decide) (by decide)]
    rw [wordKept e d26 (by decide) (by decide) (by decide)]
    rw [wordKept e d21 (by decide) (by decide) (by decide)]
    rw [wordKept e d20 (by decide) (by decide) (by decide)]
    rw [mem18,word_roundtrip]
  · rw [show spot s 816 + 8 = spot s 824 by unfold spot atByte; rw [BitVec.add_assoc];rfl]
    rw [wordKept e d28 (by decide) (by decide) (by decide)]
    rw [wordKept e d26 (by decide) (by decide) (by decide)]
    rw [wordKept e d21 (by decide) (by decide) (by decide)]
    rw [mem20,word_roundtrip]
  · rw [show spot s 816 + 16 = spot s 832 by unfold spot atByte; rw [BitVec.add_assoc];rfl]
    rw [wordKept e d28 (by decide) (by decide) (by decide)]
    rw [wordKept e d26 (by decide) (by decide) (by decide)]
    rw [wordKept e d21 (by decide) (by decide) (by decide)]
    rw [wordKept e d20 (by decide) (by decide) (by decide)]
    rw [wordKept e d18 (by decide) (by decide) (by decide)]
    rw [mem13,word_roundtrip]
  · change z28.mem.read64 (spot s 872) = _
    rw [wordKept e d28 (by decide) (by decide) (by decide)]
    rw [mem26,word_roundtrip]
  · rw [show spot s 872 + 8 = spot s 880 by unfold spot atByte; rw [BitVec.add_assoc];rfl]
    rw [mem28,word_roundtrip]
  · rw [show spot s 872 + 16 = spot s 888 by unfold spot atByte; rw [BitVec.add_assoc];rfl]
    rw [wordKept e d28 (by decide) (by decide) (by decide)]
    rw [wordKept e d26 (by decide) (by decide) (by decide)]
    rw [mem21,word_roundtrip]

end Quic.HkdfExtract.ARM64
