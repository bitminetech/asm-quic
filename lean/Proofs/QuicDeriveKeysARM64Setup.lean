import Proofs.QuicDeriveKeysARM64Grants
namespace Quic.DeriveKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base a p : Address} {s t u v : State} {os : OS} {k : Part} {done : List UInt8}

def keyLog (base : Address) : List Event :=
  [⟨base+28,4,[]⟩,⟨base+32,4,[]⟩,⟨base+36,4,[]⟩,⟨base+40,4,[]⟩,⟨base+44,4,[]⟩,⟨base+48,4,[]⟩,⟨base+52,4,[]⟩,⟨base+56,4,[]⟩,⟨base+60,4,[]⟩,⟨base+64,4,[]⟩]

theorem keyPath (e : Entry base s) :
    ∃ u, Path base (saving base s 6) (keyLog base) u ∧ Ready base s u .key [] := by
  have code := (start e).image e
  let v7 := (saving base s 6)
  have pc7 : v7.pc = base+28 := rfl
  have p7 := one (s:=v7) (k:=7) code (by decide) pc7 (start e).live dec7 (op7_eq _ _)
  let v8 := op7 v7
  have pc8 : v8.pc = base+32 := by
    change v7.pc+4 = _
    rw [pc7,BitVec.add_assoc];rfl
  have p8 := one (s:=v8) (k:=8) code (by decide) pc8 (start e).live dec8 (op8_eq _ _)
  let v9 := op8 v8
  have pc9 : v9.pc = base+36 := by
    change v8.pc+4 = _
    rw [pc8,BitVec.add_assoc];rfl
  have p9 := one (s:=v9) (k:=9) code (by decide) pc9 (start e).live dec9 (op9_eq _ _)
  let v10 := op9 v9
  have pc10 : v10.pc = base+40 := by
    change v9.pc+4 = _
    rw [pc9,BitVec.add_assoc];rfl
  have p10 := one (s:=v10) (k:=10) code (by decide) pc10 (start e).live dec10 (op10_eq _ _)
  let v11 := op10 v10
  have pc11 : v11.pc = base+44 := by
    change v10.pc+4 = _
    rw [pc10,BitVec.add_assoc];rfl
  have p11 := one (s:=v11) (k:=11) code (by decide) pc11 (start e).live dec11 (op11_eq _ _)
  let v12 := op11 v11
  have pc12 : v12.pc = base+48 := by
    change v11.pc+4 = _
    rw [pc11,BitVec.add_assoc];rfl
  have p12 := one (s:=v12) (k:=12) code (by decide) pc12 (start e).live dec12 (op12_eq _ _)
  let v13 := op12 v12
  have pc13 : v13.pc = base+52 := by
    change v12.pc+4 = _
    rw [pc12,BitVec.add_assoc];rfl
  have p13 := one (s:=v13) (k:=13) code (by decide) pc13 (start e).live dec13 (op13_eq _ _)
  let v14 := op13 v13
  have pc14 : v14.pc = base+56 := by
    change v13.pc+4 = _
    rw [pc13,BitVec.add_assoc];rfl
  have p14 := one (s:=v14) (k:=14) code (by decide) pc14 (start e).live dec14 (op14_eq _ _)
  let v15 := op14 v14
  have pc15 : v15.pc = base+60 := by
    change v14.pc+4 = _
    rw [pc14,BitVec.add_assoc];rfl
  have p15 := one (s:=v15) (k:=15) code (by decide) pc15 (start e).live dec15 (op15_eq _ _)
  let v16 := op15 v15
  have pc16 : v16.pc = base+64 := by
    change v15.pc+4 = _
    rw [pc15,BitVec.add_assoc];rfl
  have p16 := one (s:=v16) (k:=16) code (by decide) pc16 (start e).live dec16 (op16_eq _ _)
  let u := op16 v16
  refine ⟨u,p7.trans (p8.trans (p9.trans (p10.trans (p11.trans (p12.trans (p13.trans (p14.trans (p15.trans (p16))))))))),
    (start e).move rfl rfl (start e).live,⟨rfl,rfl⟩,?_,?_,?_⟩
  · change v16.pc+(-640) = base-576
    rw [pc16];bv_omega
  · change v16.pc+4 = base+68
    rw [pc16,BitVec.add_assoc];rfl
  · change Quic.ExpandLabel.Args.mk (reg s 0) (v10.pc+4742) 8 0 0 16 (reg s 1+0) = _
    rw [pc10,BitVec.add_assoc]
    unfold args pointers atByte
    simp [Part.literal,Part.start,BitVec.add_assoc]
    all_goals decide

def ivLog (base : Address) : List Event :=
  [⟨base+68,4,[]⟩,⟨base+72,4,[]⟩,⟨base+76,4,[]⟩,⟨base+80,4,[]⟩,⟨base+84,4,[]⟩,⟨base+88,4,[]⟩,⟨base+92,4,[]⟩,⟨base+96,4,[]⟩]

theorem ivPath (e : Entry base s) (r : Resident base s t done) (hold : Held s t)
    (loc : t.pc = base+68) :
    ∃ u, Path base t (ivLog base) u ∧ Ready base s u .iv done := by
  have code := r.image e
  let v17 := t
  have pc17 : v17.pc = base+68 := loc
  have p17 := one (s:=v17) (k:=17) code (by decide) pc17 r.live dec17 (op17_eq _ _)
  let v18 := op17 v17
  have pc18 : v18.pc = base+72 := by
    change v17.pc+4 = _
    rw [pc17,BitVec.add_assoc];rfl
  have p18 := one (s:=v18) (k:=18) code (by decide) pc18 r.live dec18 (op18_eq _ _)
  let v19 := op18 v18
  have pc19 : v19.pc = base+76 := by
    change v18.pc+4 = _
    rw [pc18,BitVec.add_assoc];rfl
  have p19 := one (s:=v19) (k:=19) code (by decide) pc19 r.live dec19 (op19_eq _ _)
  let v20 := op19 v19
  have pc20 : v20.pc = base+80 := by
    change v19.pc+4 = _
    rw [pc19,BitVec.add_assoc];rfl
  have p20 := one (s:=v20) (k:=20) code (by decide) pc20 r.live dec20 (op20_eq _ _)
  let v21 := op20 v20
  have pc21 : v21.pc = base+84 := by
    change v20.pc+4 = _
    rw [pc20,BitVec.add_assoc];rfl
  have p21 := one (s:=v21) (k:=21) code (by decide) pc21 r.live dec21 (op21_eq _ _)
  let v22 := op21 v21
  have pc22 : v22.pc = base+88 := by
    change v21.pc+4 = _
    rw [pc21,BitVec.add_assoc];rfl
  have p22 := one (s:=v22) (k:=22) code (by decide) pc22 r.live dec22 (op22_eq _ _)
  let v23 := op22 v22
  have pc23 : v23.pc = base+92 := by
    change v22.pc+4 = _
    rw [pc22,BitVec.add_assoc];rfl
  have p23 := one (s:=v23) (k:=23) code (by decide) pc23 r.live dec23 (op23_eq _ _)
  let v24 := op23 v23
  have pc24 : v24.pc = base+96 := by
    change v23.pc+4 = _
    rw [pc23,BitVec.add_assoc];rfl
  have p24 := one (s:=v24) (k:=24) code (by decide) pc24 r.live dec24 (op24_eq _ _)
  let u := op24 v24
  refine ⟨u,p17.trans (p18.trans (p19.trans (p20.trans (p21.trans (p22.trans (p23.trans (p24))))))),
    r.move rfl rfl r.live,⟨hold.src,hold.dst⟩,?_,?_,?_⟩
  · change v24.pc+(-672) = base-576
    rw [pc24];bv_omega
  · change v24.pc+4 = base+100
    rw [pc24,BitVec.add_assoc];rfl
  · change Quic.ExpandLabel.Args.mk (reg t 19) (v18.pc+4718) 7 0 0 12 (reg t 20+16) = _
    rw [pc18,BitVec.add_assoc,hold.src,hold.dst]
    unfold args pointers atByte
    simp [Part.literal,Part.start,BitVec.add_assoc]
    all_goals decide

def hpLog (base : Address) : List Event :=
  [⟨base+104,4,[]⟩,⟨base+108,4,[]⟩,⟨base+112,4,[]⟩,⟨base+116,4,[]⟩,⟨base+120,4,[]⟩,⟨base+124,4,[]⟩,⟨base+128,4,[]⟩,⟨base+132,4,[]⟩]

theorem hpPath (e : Entry base s) (r : Resident base s t done) (hold : Held s t)
    (loc : t.pc = base+104) :
    ∃ u, Path base t (hpLog base) u ∧ Ready base s u .hp done := by
  have code := r.image e
  let v26 := t
  have pc26 : v26.pc = base+104 := loc
  have p26 := one (s:=v26) (k:=26) code (by decide) pc26 r.live dec26 (op26_eq _ _)
  let v27 := op26 v26
  have pc27 : v27.pc = base+108 := by
    change v26.pc+4 = _
    rw [pc26,BitVec.add_assoc];rfl
  have p27 := one (s:=v27) (k:=27) code (by decide) pc27 r.live dec27 (op27_eq _ _)
  let v28 := op27 v27
  have pc28 : v28.pc = base+112 := by
    change v27.pc+4 = _
    rw [pc27,BitVec.add_assoc];rfl
  have p28 := one (s:=v28) (k:=28) code (by decide) pc28 r.live dec28 (op28_eq _ _)
  let v29 := op28 v28
  have pc29 : v29.pc = base+116 := by
    change v28.pc+4 = _
    rw [pc28,BitVec.add_assoc];rfl
  have p29 := one (s:=v29) (k:=29) code (by decide) pc29 r.live dec29 (op29_eq _ _)
  let v30 := op29 v29
  have pc30 : v30.pc = base+120 := by
    change v29.pc+4 = _
    rw [pc29,BitVec.add_assoc];rfl
  have p30 := one (s:=v30) (k:=30) code (by decide) pc30 r.live dec30 (op30_eq _ _)
  let v31 := op30 v30
  have pc31 : v31.pc = base+124 := by
    change v30.pc+4 = _
    rw [pc30,BitVec.add_assoc];rfl
  have p31 := one (s:=v31) (k:=31) code (by decide) pc31 r.live dec31 (op31_eq _ _)
  let v32 := op31 v31
  have pc32 : v32.pc = base+128 := by
    change v31.pc+4 = _
    rw [pc31,BitVec.add_assoc];rfl
  have p32 := one (s:=v32) (k:=32) code (by decide) pc32 r.live dec32 (op32_eq _ _)
  let v33 := op32 v32
  have pc33 : v33.pc = base+132 := by
    change v32.pc+4 = _
    rw [pc32,BitVec.add_assoc];rfl
  have p33 := one (s:=v33) (k:=33) code (by decide) pc33 r.live dec33 (op33_eq _ _)
  let u := op33 v33
  refine ⟨u,p26.trans (p27.trans (p28.trans (p29.trans (p30.trans (p31.trans (p32.trans (p33))))))),
    r.move rfl rfl r.live,⟨hold.src,hold.dst⟩,?_,?_,?_⟩
  · change v33.pc+(-708) = base-576
    rw [pc33];bv_omega
  · change v33.pc+4 = base+136
    rw [pc33,BitVec.add_assoc];rfl
  · change Quic.ExpandLabel.Args.mk (reg t 19) (v27.pc+4689) 7 0 0 16 (reg t 20+32) = _
    rw [pc27,BitVec.add_assoc,hold.src,hold.dst]
    unfold args pointers atByte
    simp [Part.literal,Part.start,BitVec.add_assoc]
    all_goals decide

end Quic.DeriveKeys.ARM64
