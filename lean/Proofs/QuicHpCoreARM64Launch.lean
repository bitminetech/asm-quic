import Proofs.QuicHpCoreARM64Local
namespace Quic.HpCore.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}




def launchLog (base : Address) (s : State) :=
  prefixLog base s.sp ++
  [⟨base+28,4,[]⟩,
   ⟨base+32,4,[]⟩,
   ⟨base+36,4,[(.read,reg s 1,8)]⟩,
   ⟨base+40,4,[(.read,reg s 1+8,8)]⟩,
   ⟨base+44,4,[(.write,staging s+80,16)]⟩,
   ⟨base+48,4,[]⟩,
   ⟨base+52,4,[(.write,staging s+16,8)]⟩,
   ⟨base+56,4,[]⟩,
   ⟨base+60,4,[]⟩,
   ⟨base+64,4,[]⟩,
   ⟨base+68,4,[]⟩,
   ⟨base+72,4,[(.write,staging s,8)]⟩,
   ⟨base+76,4,[]⟩,
   ⟨base+80,4,[(.write,staging s+8,8)]⟩,
   ⟨base+84,4,[(.write,staging s+24,16)]⟩,
   ⟨base+88,4,[]⟩,
   ⟨base+92,4,[(.write,staging s+40,8)]⟩,
   ⟨base+96,4,[]⟩,
   ⟨base+100,4,[]⟩,
   ⟨base+104,4,[]⟩,
   ⟨base+108,4,[]⟩]

def pack (sp : Address) (m : Memory) (src : Address) :=
  let a := m.write64 (sp+80) (m.read64 (src+0))
  let b := a.write64 (sp+80+8) (m.read64 (src+8))
  let c := b.write64 (sp+16) 16
  let d := c.write64 (sp+0) 40
  let f := d.write64 (sp+8) 24
  let g := f.write64 (sp+24) 0
  let h := g.write64 (sp+24+8) 0
  h.write64 (sp+40) 40

structure Issued (os : OS) (base : Address) (s t : State) : Prop where
  pc : t.pc = childPC os base
  live : t.status = .Running
  sp : t.sp = staging s
  key : reg t 0 = reg s 0
  sample : reg t 1 = staging s+80
  input : reg t 2 = staging s
  output : reg t 3 = staging s+40
  mask : reg t 20 = reg s 2
  ret : reg t 30 = base+112
  fixed : Local s t.mem
  memory : t.mem = pack (staging s) (saves s 6) (reg s 1)

theorem childAddress (os : OS) (base : Address) :
    base+108+(if win os then -34332 else 74020) = childPC os base := by
  unfold childPC
  split <;> bv_omega

theorem launch (e : Entry os base s) :
    ∃ t, Path (win os) base s (launchLog base s) t ∧ Issued os base s t := by
  let z7 := saving base s 6
  have f7 := initial e
  have c7 : z7.pc = base+28 := rfl
  have p7 := one (s:=z7) (t:=op7 z7) (k:=7) (f7.code e) (by decide) c7 e.live
    (dec7 (win os)) (op7_eq _ z7)
  let z8 := op7 z7
  have c8 : z8.pc = base+32 := by
    change z7.pc+4 = _
    rw [c7,BitVec.add_assoc];rfl
  have sp : z8.sp = staging s := by
    change s.sp-96-96 = _
    unfold staging; bv_omega
  have al : z8.spAligned = true := by
    apply aligned
    rw [sp,e.stageNat]
    have := spMod e
    have := e.room
    omega
  have p8 := one (s:=z8) (t:=op8 z8) (k:=8) (f7.code e) (by decide) c8 e.live
    (dec8 (win os)) (op8_eq _ z8)
  let z9 := op8 z8
  have c9 : z9.pc = base+36 := by
    change z8.pc+4 = _
    rw [c8,BitVec.add_assoc];rfl
  have p9 := one (s:=z9) (t:=op9 z9) (k:=9) (f7.code e) (by decide) c9 e.live
    (dec9 (win os)) (op9_eq _ z9 (f7.stable.keep.readable _ _ (e.sampleRead 0 8 (by decide))))
  let z10 := op9 z9
  have c10 : z10.pc = base+40 := by
    change z9.pc+4 = _
    rw [c9,BitVec.add_assoc];rfl
  have p10 := one (s:=z10) (t:=op10 z10) (k:=10) (f7.code e) (by decide) c10 e.live
    (dec10 (win os)) (op10_eq _ z10 (f7.stable.keep.readable _ _ (e.sampleRead 8 8 (by decide))))
  let z11 := op10 z10
  have c11 : z11.pc = base+44 := by
    change z10.pc+4 = _
    rw [c10,BitVec.add_assoc];rfl
  have w11 : z11.mem.canWrite (z8.sp+80) 8 = true := by
    rw [sp]
    exact (writable f7.stable.keep _ _).trans (e.grant 80 (by decide))
  have q11 : z11.mem.canWrite (z8.sp+80+8) 8 = true := by
    rw [sp,BitVec.add_assoc]
    exact (writable f7.stable.keep _ _).trans (e.grant 88 (by decide))
  have p11 := one (s:=z11) (t:=op11 z11) (k:=11) (f7.code e) (by decide) c11 e.live
    (dec11 (win os)) (op11_eq _ z11 al w11 q11)
  change Path (win os) base z11 [⟨base+44,4,[(.write,z8.sp+80,16)]⟩] _ at p11
  rw [sp] at p11
  let z12 := op11 z11
  have c12 : z12.pc = base+48 := by
    change z11.pc+4 = _
    rw [c11,BitVec.add_assoc];rfl
  have f12 : Local s z12.mem := by
    change Local s ((z11.mem.write64 (z8.sp+80) (reg z11 9)).write64 (z8.sp+80+8) (reg z11 10))
    rw [sp,BitVec.add_assoc]
    exact (f7.write e _ 80 (by decide)).write e _ 88 (by decide)
  have p12 := one (s:=z12) (t:=op12 z12) (k:=12) (f12.code e) (by decide) c12 e.live
    (dec12 (win os)) (op12_eq _ z12)
  let z13 := op12 z12
  have c13 : z13.pc = base+52 := by
    change z12.pc+4 = _
    rw [c12,BitVec.add_assoc];rfl
  have w13 : z13.mem.canWrite (z8.sp+16) 8 = true := by
    rw [sp]
    exact (writable f12.stable.keep _ _).trans (e.grant 16 (by decide))
  have p13 := one (s:=z13) (t:=op13 z13) (k:=13) (f12.code e) (by decide) c13 e.live
    (dec13 (win os)) (op13_eq _ z13 al w13)
  change Path (win os) base z13 [⟨base+52,4,[(.write,z8.sp+16,8)]⟩] _ at p13
  rw [sp] at p13
  let z14 := op13 z13
  have c14 : z14.pc = base+56 := by
    change z13.pc+4 = _
    rw [c13,BitVec.add_assoc];rfl
  have f14 : Local s z14.mem := by
    change Local s (z13.mem.write64 (z8.sp+16) (reg z13 10))
    rw [sp]
    exact (f12.write e _ 16 (by decide))
  have p14 := one (s:=z14) (t:=op14 z14) (k:=14) (f14.code e) (by decide) c14 e.live
    (dec14 (win os)) (op14_eq _ z14)
  let z15 := op14 z14
  have c15 : z15.pc = base+60 := by
    change z14.pc+4 = _
    rw [c14,BitVec.add_assoc];rfl
  have p15 := one (s:=z15) (t:=op15 z15) (k:=15) (f14.code e) (by decide) c15 e.live
    (dec15 (win os)) (op15_eq _ z15)
  let z16 := op15 z15
  have c16 : z16.pc = base+64 := by
    change z15.pc+4 = _
    rw [c15,BitVec.add_assoc];rfl
  have p16 := one (s:=z16) (t:=op16 z16) (k:=16) (f14.code e) (by decide) c16 e.live
    (dec16 (win os)) (op16_eq _ z16)
  let z17 := op16 z16
  have c17 : z17.pc = base+68 := by
    change z16.pc+4 = _
    rw [c16,BitVec.add_assoc];rfl
  have p17 := one (s:=z17) (t:=op17 z17) (k:=17) (f14.code e) (by decide) c17 e.live
    (dec17 (win os)) (op17_eq _ z17)
  let z18 := op17 z17
  have c18 : z18.pc = base+72 := by
    change z17.pc+4 = _
    rw [c17,BitVec.add_assoc];rfl
  have w18 : z18.mem.canWrite (z8.sp+0) 8 = true := by
    rw [sp]
    exact (writable f14.stable.keep _ _).trans (e.grant 0 (by decide))
  have p18 := one (s:=z18) (t:=op18 z18) (k:=18) (f14.code e) (by decide) c18 e.live
    (dec18 (win os)) (op18_eq _ z18 al w18)
  change Path (win os) base z18 [⟨base+72,4,[(.write,z8.sp,8)]⟩] _ at p18
  rw [sp] at p18
  let z19 := op18 z18
  have c19 : z19.pc = base+76 := by
    change z18.pc+4 = _
    rw [c18,BitVec.add_assoc];rfl
  have f19 : Local s z19.mem := by
    change Local s (z18.mem.write64 (z8.sp+0) (reg z18 17))
    rw [sp]
    exact (f14.write e _ 0 (by decide))
  have p19 := one (s:=z19) (t:=op19 z19) (k:=19) (f19.code e) (by decide) c19 e.live
    (dec19 (win os)) (op19_eq _ z19)
  let z20 := op19 z19
  have c20 : z20.pc = base+80 := by
    change z19.pc+4 = _
    rw [c19,BitVec.add_assoc];rfl
  have w20 : z20.mem.canWrite (z8.sp+8) 8 = true := by
    rw [sp]
    exact (writable f19.stable.keep _ _).trans (e.grant 8 (by decide))
  have p20 := one (s:=z20) (t:=op20 z20) (k:=20) (f19.code e) (by decide) c20 e.live
    (dec20 (win os)) (op20_eq _ z20 al w20)
  change Path (win os) base z20 [⟨base+80,4,[(.write,z8.sp+8,8)]⟩] _ at p20
  rw [sp] at p20
  let z21 := op20 z20
  have c21 : z21.pc = base+84 := by
    change z20.pc+4 = _
    rw [c20,BitVec.add_assoc];rfl
  have f21 : Local s z21.mem := by
    change Local s (z20.mem.write64 (z8.sp+8) (reg z20 17))
    rw [sp]
    exact (f19.write e _ 8 (by decide))
  have w21 : z21.mem.canWrite (z8.sp+24) 8 = true := by
    rw [sp]
    exact (writable f21.stable.keep _ _).trans (e.grant 24 (by decide))
  have q21 : z21.mem.canWrite (z8.sp+24+8) 8 = true := by
    rw [sp,BitVec.add_assoc]
    exact (writable f21.stable.keep _ _).trans (e.grant 32 (by decide))
  have p21 := one (s:=z21) (t:=op21 z21) (k:=21) (f21.code e) (by decide) c21 e.live
    (dec21 (win os)) (op21_eq _ z21 al w21 q21)
  change Path (win os) base z21 [⟨base+84,4,[(.write,z8.sp+24,16)]⟩] _ at p21
  rw [sp] at p21
  let z22 := op21 z21
  have c22 : z22.pc = base+88 := by
    change z21.pc+4 = _
    rw [c21,BitVec.add_assoc];rfl
  have f22 : Local s z22.mem := by
    change Local s ((z21.mem.write64 (z8.sp+24) 0).write64 (z8.sp+24+8) 0)
    rw [sp,BitVec.add_assoc]
    exact (f21.write e _ 24 (by decide)).write e _ 32 (by decide)
  have p22 := one (s:=z22) (t:=op22 z22) (k:=22) (f22.code e) (by decide) c22 e.live
    (dec22 (win os)) (op22_eq _ z22)
  let z23 := op22 z22
  have c23 : z23.pc = base+92 := by
    change z22.pc+4 = _
    rw [c22,BitVec.add_assoc];rfl
  have w23 : z23.mem.canWrite (z8.sp+40) 8 = true := by
    rw [sp]
    exact (writable f22.stable.keep _ _).trans (e.grant 40 (by decide))
  have p23 := one (s:=z23) (t:=op23 z23) (k:=23) (f22.code e) (by decide) c23 e.live
    (dec23 (win os)) (op23_eq _ z23 al w23)
  change Path (win os) base z23 [⟨base+92,4,[(.write,z8.sp+40,8)]⟩] _ at p23
  rw [sp] at p23
  let z24 := op23 z23
  have c24 : z24.pc = base+96 := by
    change z23.pc+4 = _
    rw [c23,BitVec.add_assoc];rfl
  have f24 : Local s z24.mem := by
    change Local s (z23.mem.write64 (z8.sp+40) (reg z23 9))
    rw [sp]
    exact (f22.write e _ 40 (by decide))
  have p24 := one (s:=z24) (t:=op24 z24) (k:=24) (f24.code e) (by decide) c24 e.live
    (dec24 (win os)) (op24_eq _ z24)
  let z25 := op24 z24
  have c25 : z25.pc = base+100 := by
    change z24.pc+4 = _
    rw [c24,BitVec.add_assoc];rfl
  have p25 := one (s:=z25) (t:=op25 z25) (k:=25) (f24.code e) (by decide) c25 e.live
    (dec25 (win os)) (op25_eq _ z25)
  let z26 := op25 z25
  have c26 : z26.pc = base+104 := by
    change z25.pc+4 = _
    rw [c25,BitVec.add_assoc];rfl
  have p26 := one (s:=z26) (t:=op26 z26) (k:=26) (f24.code e) (by decide) c26 e.live
    (dec26 (win os)) (op26_eq _ z26)
  let z27 := op26 z26
  have c27 : z27.pc = base+108 := by
    change z26.pc+4 = _
    rw [c26,BitVec.add_assoc];rfl
  have dc : Arm64.decode (words (win os))[27]! = some (.bl (if win os then -34332 else 74020)) := by
    rw [dec27]; split <;> rfl
  have p27 := one (s:=z27) (t:=op27 (win os) z27) (k:=27) (f24.code e) (by decide) c27 e.live
    dc (op27_eq (win os) _ z27)
  let z28 := op27 (win os) z27
  refine ⟨z28,(prefixPath e).trans (p7.trans (p8.trans (p9.trans (p10.trans (p11.trans (p12.trans (p13.trans (p14.trans (p15.trans (p16.trans (p17.trans (p18.trans (p19.trans (p20.trans (p21.trans (p22.trans (p23.trans (p24.trans (p25.trans (p26.trans (p27))))))))))))))))))))),
    ?_,e.live,sp,rfl,?_,?_,?_,rfl,?_,f24,?_⟩
  · change z27.pc+(if win os then -34332 else 74020) = _
    rw [c27]; exact childAddress os base
  · exact congrArg (· + 80) sp
  · change z8.sp+0#64 = _
    rw [sp,BitVec.add_zero]
  · exact congrArg (· + 40) sp
  · change z27.pc+4 = _
    rw [c27,BitVec.add_assoc];rfl
  · have mov : reg z18 17 = 40 := by
      change ((40#64 &&& ~~~(65535#64 <<< 16)) &&& ~~~(65535#64 <<< 32)) &&& ~~~(65535#64 <<< 48) = 40
      decide +kernel
    have first : z12.mem = ((saves s 6).write64 (z8.sp+80) ((saves s 6).read64 (reg s 1+0))).write64
        (z8.sp+80+8) ((saves s 6).read64 (reg s 1+8)) := by rfl
    have second : z19.mem = (z12.mem.write64 (z8.sp+16) 16).write64 (z8.sp+0) 40 := by
      change (z12.mem.write64 (z8.sp+16) 16).write64 (z8.sp+0) (reg z18 17) = _
      rw [mov]
    change (((z19.mem.write64 (z8.sp+8) 24).write64 (z8.sp+24) 0).write64
      (z8.sp+24+8) 0).write64 (z8.sp+40) 40 = _
    rw [second,first,sp]
    rfl

#print axioms launch

end Quic.HpCore.ARM64
