import Proofs.QuicInitialDeriveARM64Local

namespace Quic.InitialDerive.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


def initLog (base : Address) (s : State) :=
  prefixLog base s.sp ++
  [⟨base+32,4,[]⟩,⟨base+36,4,[]⟩,⟨base+40,4,[(.read,reg s 1,8)]⟩,
   ⟨base+44,4,[]⟩,⟨base+48,4,[(.write,work s+16,8)]⟩,⟨base+52,4,[]⟩,
   ⟨base+56,4,[]⟩,⟨base+60,4,[]⟩,⟨base+64,4,[]⟩,
   ⟨base+68,4,[(.write,work s,8)]⟩,⟨base+72,4,[]⟩,⟨base+76,4,[(.write,work s+8,8)]⟩]

theorem initSalt (e : Entry os base s) :
    ∃ t, Path (win os) base s (initLog base s) t ∧ At base s t 80 ∧
      Header t.mem.read64 (spot s 1504) 20 := by
  let z8 := start base s
  have pc8 : z8.pc = base+32 := by
    change base+28+4 = _
    rw [BitVec.add_assoc];rfl
  have sp : z8.sp = work s := by
    change s.sp-112-288 = _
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
  have addr : reg z10 19 = reg s 1 := rfl
  have g10 : z10.mem.canRead (reg z10 19) 8 = true := by
    rw [addr]
    apply f8.stable.keep.readable
    simpa [offset] using e.cidRead 0 8 (by decide)
  have len : z10.mem.read64 (reg z10 19) = s.mem.read64 (reg s 1) := by
    rw [addr]
    apply read64_agrees
    intro j hj
    exact f8.unchanged _ (e.off.mpr (e.buffers.cid.away (show j < 32 by omega)))
  have p10 := one (s:=z10) (k:=10) (f8.code e) (by decide) pc10 e.live (dec10 (win os))
    (op10_eq _ z10 g10)
  change Path (win os) base z10 [⟨base+40,4,[(.read,reg z10 19,8)]⟩] _ at p10
  rw [addr] at p10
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
  have a12 : z12.sp+16 = spot s 1520 := by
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
  have mem13 : z13.mem = z8.mem.write64 (spot s 1520) (20) := by
    rw [← a12];rfl
  have d13 : Changed s 1520 8 z8.mem z13.mem := by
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
  have a17 : z17.sp = spot s 1504 := by
    rw [sp17];exact workSpot s
  have g17 : z17.mem.canWrite (z17.sp) 8 = true := by
    rw [a17];exact f13.permit e (by decide)
  have p17 := one (s:=z17) (k:=17) (f13.code e) (by decide) pc17 e.live (dec17 (win os))
    (op17_eq _ z17 (workAlign e sp17) (by simpa using g17))
  change Path (win os) base z17 [⟨base+68,4,[(.write,z17.sp,8)]⟩] _ at p17
  rw [sp17] at p17
  let z18 := op17 z17
  have pc18 : z18.pc = base+72 := by
    change z17.pc+4 = _
    rw [pc17,BitVec.add_assoc];rfl
  have mem18 : z18.mem = z13.mem.write64 (spot s 1504) (48) := by
    have value : reg z17 17 = 48 := by
      simp (config := {decide := true}) [State.readReg64,z17,z16,z15,z14,op16,op15,op14,op13,reg,Quic.HeapFree.ARM64.reg,RegFile.read,RegFile.write]
    change z17.mem.write64 (z17.sp+0) (reg z17 17) = _
    rw [show z17.sp+0 = z17.sp by simp,a17,value];rfl
  have d18 : Changed s 1504 8 z13.mem z18.mem := by
    rw [mem18];exact stored e _ _ (by decide)
  have f18 : Local s z18.mem := f13.next e d18 (by decide) (by decide) (by decide)
  have p18 := one (s:=z18) (k:=18) (f18.code e) (by decide) pc18 e.live (dec18 (win os))
    (op18_eq _ z18)
  let z19 := op18 z18
  have pc19 : z19.pc = base+76 := by
    change z18.pc+4 = _
    rw [pc18,BitVec.add_assoc];rfl
  have sp19 : z19.sp = work s := sp
  have a19 : z19.sp+8 = spot s 1512 := by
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
  have mem20 : z20.mem = z18.mem.write64 (spot s 1512) (24) := by
    rw [← a19];rfl
  have d20 : Changed s 1512 8 z18.mem z20.mem := by
    rw [mem20];exact stored e _ _ (by decide)
  have f20 : Local s z20.mem := f18.next e d20 (by decide) (by decide) (by decide)
  refine ⟨z20,(prefixPath e).trans (p8.trans (p9.trans (p10.trans (p11.trans
    (p12.trans (p13.trans (p14.trans (p15.trans (p16.trans (p17.trans (p18.trans p19))))))))))),
    ⟨pc20,e.live,sp,len,rfl,rfl,f20⟩,?_,?_,?_⟩
  · rw [wordKept e d20 (by decide) (by decide) (by decide),mem18,word_roundtrip]
  · rw [show atByte (spot s 1504) 8 = spot s 1512 from plus _ _ _,mem20,word_roundtrip]
  · rw [show atByte (spot s 1504) 16 = spot s 1520 from plus _ _ _]
    rw [wordKept e d20 (by decide) (by decide) (by decide)]
    rw [wordKept e d18 (by decide) (by decide) (by decide),mem13,word_roundtrip]
    rfl

#print axioms initSalt
end Quic.InitialDerive.ARM64
