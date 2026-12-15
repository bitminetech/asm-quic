import Proofs.QuicV2RISCV64Out

noncomputable section
namespace Quic.V2.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress wireBytes)
open Quic.Put24.Contract (Load)
open Registered (Public)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

variable {x y w : Nat}

theorem commit (h : Grants g) (f : Safe g m) (pc : At g m 138)
    (fields : Fields g x m) (v : m.regs.get? .x11 = some (BitVec.ofNat 64 y))
    (n : m.regs.get? .x5 = some (BitVec.ofNat 64 w))
    (ref : result g.input = .ok (w,x,y)) :
    ∃ t, Chain g m [wr g.key 138 g.out,wr g.key 142 (relativeAddress g.out 8),
      wr g.key 146 (relativeAddress g.out 16),bare g.key 150,bare g.key 152] t ∧ Exit g t := by
  let a := emit g m 142 0 (BitVec.ofNat 64 x)
  have ca := run138 h f.toFrame pc fields.first fields.out
  have fa : ExitFrame g a := f.exit.emitAt h _ _ (by decide) _
  let b := emit g a 146 1 (BitVec.ofNat 64 y)
  have cb := run142 (x := BitVec.ofNat 64 y) h fa.toFrame (read_put _ _ _)
    (by simp (disch := decide) only [a,emit,publish,wordRegs,phase,read_put_other,v])
    (by simp (disch := decide) only [a,emit,publish,wordRegs,phase,read_put_other,fields.out])
  have fb : ExitFrame g b := fa.emitAt h _ _ (by decide) _
  let c := emit g b 150 2 (BitVec.ofNat 64 w)
  have cc := run146 (x := BitVec.ofNat 64 w) h fb.toFrame (read_put _ _ _)
    (by simp (disch := decide) only [b,a,emit,publish,wordRegs,phase,read_put_other,n])
    (by simp (disch := decide) only [b,a,emit,publish,wordRegs,phase,read_put_other,fields.out])
  have fc : ExitFrame g c := fb.emitAt h _ _ (by decide) _
  let d := assign g c 152 .x10 0
  have cd := run150 h fc.toFrame (read_put _ _ _)
  have fd : ExitFrame g d :=
    ((fc.set .nextPC _ (by decide) (by decide)).set .x10 _ (by decide) (by decide)).set _ _ (by decide) (by decide)
  let t := hop g d 154 156
  have ct := run152Taken h fd.toFrame (read_put _ _ _)
  have ft : ExitFrame g t :=
    ((fd.set .nextPC _ (by decide) (by decide)).set .nextPC _ (by decide) (by decide)).set _ _ (by decide) (by decide)
  have path := ca.append (cb.append (cc.append (cd.append ct)))
  rw [show outAt g 0 = g.out by simp [outAt,relativeAddress]] at path
  refine ⟨t,path,ft,read_put _ _ _,.inr ⟨_,ref,?_,ft.ram,?_,?_,?_⟩⟩
  · simp (disch := decide) only [t,hop,go,d,assign,phase,read_put_other,read_put]
  · exact (publishOther (m := b) h (i := 2) (j := 0) (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 w)).trans ((publishOther (m := a) h (i := 1) (j := 0)
        (by decide) (by decide) (by decide) (BitVec.ofNat 64 y)).trans
        (publishAt (m := m) h (i := 0) (by decide) _))
  · exact (publishOther (m := b) h (i := 2) (j := 1) (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 w)).trans (publishAt (m := a) h (i := 1) (by decide) _)
  · exact publishAt (m := b) h (i := 2) (by decide) _

theorem goodRoute (h : Grants g) (f : Safe g m) (pc : At g m 118) (fields : Fields g x m)
    (width : g.word m (slot g 128) = BitVec.ofNat 64 w)
    (value : g.word m (slot g 136) = BitVec.ofNat 64 y)
    (cur : g.word m (slot g 144) = cursor g.key)
    (more : g.key.first < g.n.toNat) (fit : w ≤ (count g.key).toNat)
    (ref : result g.input = .ok (g.key.first+w,x,y)) :
    ∃ t, Chain g m (goodRows g.key) t ∧ Exit g t := by
  let a := assign g m 120 .x12 (BitVec.ofNat 64 w)
  have ca := run118 h f.toFrame pc f.sp
  rw [width] at ca
  have fa : Safe g a := f.assignAt _ _ _ (by decide) (by decide)
  let b := assign g a 122 .x11 (BitVec.ofNat 64 y)
  have cb := run120 h fa.toFrame (read_put _ _ _) fa.sp
  rw [show g.word a (slot g 136) = BitVec.ofNat 64 y from value] at cb
  have fb : Safe g b := fa.assignAt _ _ _ (by decide) (by decide)
  let c := assign g b 124 .x10 (cursor g.key)
  have cc := run122 h fb.toFrame (read_put _ _ _) fb.sp
  rw [show g.word b (slot g 144) = cursor g.key from cur] at cc
  have fc : Safe g c := fb.assignAt _ _ _ (by decide) (by decide)
  let p := relativeAddress g.wire (g.key.first+w)
  have sum : cursor g.key + BitVec.ofNat 64 w = p := along _ _ _
  let d := assign g c 126 .x10 p
  have cd := run124 (x := cursor g.key) (y := BitVec.ofNat 64 w) h fc.toFrame (read_put _ _ _)
    (by simp (disch := decide) only [c,assign,read_put,read_put_other])
    (by simp (disch := decide) only [c,b,a,assign,phase,read_put,read_put_other])
  rw [sum] at cd
  have fd : Safe g d := fc.assignAt _ _ _ (by decide) (by decide)
  let e := hop g d 128 132
  have ce := run126Taken h fd.toFrame (read_put _ _ _)
  have fe : Safe g e := fd.hopTo _ _
  have nz : p ≠ 0#64 := by
    rw [countNat] at fit
    change w ≤ min 8 (g.n.toNat-g.key.first) at fit
    have extent : g.wire.toNat+g.n.toNat < 2^64 := h.owned.extent
    have pos : 0 < g.key.first := by
      change 0 < Quic.Vget.width g.n (g.read g.s) g.wire
      have hn : g.n ≠ 0 := by intro eq; rw [eq] at more; exact Nat.not_lt_zero _ more
      rw [Quic.Vget.width,if_neg hn]
      exact Nat.pow_pos (by decide)
    have eq : p.toNat = g.wire.toNat + (g.key.first+w) := offNat _ _ (by omega)
    intro zero
    rw [zero] at eq
    change 0 = _ at eq
    omega
  let u := go g e 134
  have cu := run132Fall (x := p) h fe.toFrame (read_put _ _ _)
    (by simp (disch := decide) only [e,d,hop,go,assign,phase,read_put,read_put_other]) nz
  have fu : Safe g u := fe.goTo _
  let z := assign g u 138 .x5 (p-g.wire)
  have cz := run134 (x := p) (y := g.wire) h fu.toFrame (read_put _ _ _)
    (by simp (disch := decide) only [u,e,d,hop,go,assign,phase,read_put,read_put_other])
    (by simp (disch := decide) only [u,e,d,c,b,a,hop,go,assign,phase,read_put_other,fields.wire])
  have fz : Safe g z := fu.assignAt _ _ _ (by decide) (by decide)
  have fs : Fields g x z := by
    constructor <;> simp (disch := decide) only [z,u,e,d,c,b,a,hop,go,assign,phase,read_put_other,
      fields.wire,fields.out,fields.first]
  have second : z.regs.get? .x11 = some (BitVec.ofNat 64 y) := by
    simp (disch := decide) only [z,u,e,d,c,b,hop,go,assign,phase,read_put,read_put_other]
  have size : z.regs.get? .x5 = some (BitVec.ofNat 64 (g.key.first+w)) := by
    simp (disch := decide) only [z,assign,read_put,read_put_other,p,relativeAddress]
    rw [BitVec.add_comm,BitVec.add_sub_cancel]
  obtain ⟨t,path,exit⟩ := commit h fz (read_put _ _ _) fs second size ref
  exact ⟨t,ca.append (cb.append (cc.append (cd.append (ce.append (cu.append (cz.append path)))))),exit⟩

end Quic.V2.RISCV64
