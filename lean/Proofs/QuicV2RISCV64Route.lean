import Proofs.QuicV2RISCV64Commit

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

variable {x : Nat}

theorem second (h : Grants g) (f : Safe g m) (pc : At g m 60) (fields : Fields g x m)
    (src : m.regs.get? .x10 = some (cursor g.key)) (last : m.regs.get? .x11 = some (g.wire+g.n))
    (more : g.key.first < g.n.toNat)
    (ref : Quic.Vget.reference g.input = .ok (g.key.first,x,g.input.drop g.key.first)) :
    ∃ t, Chain g m (secondPlan g.key ++ (if fits (count g.key) g.key.second then goodRows g.key
      else badRows g.key)) t ∧ Exit g t := by
  obtain ⟨a,ca,fa⟩ := setup h f pc fields src last more
  obtain ⟨b,cb,fb⟩ := loop h fa (clipped g.key) (Nat.zero_add _)
  obtain ⟨c,cc,fc⟩ := prepare h fb more
  have start := (ca.append cb).append cc
  have leaf := Leaf.invoke h fc.safe fc.args fc.n fc.width fc.bytes
  by_cases good : fits (count g.key) g.key.second
  · rw [if_pos good]
    obtain ⟨d,y,fd,next⟩ := leaf.1 good
    have ce := run116Fall h fd.safe.toFrame fd.pc fd.status (by decide)
    have fe := fd.safe.goTo 118
    have fs : Fields g x (go g d 118) := by
      constructor
      · simp (disch := decide) only [go,phase,read_put_other]
        exact (fd.preserve _ (by simp [ScratchRegister])).trans fc.wire
      · simp (disch := decide) only [go,phase,read_put_other]
        exact (fd.preserve _ (by simp [ScratchRegister])).trans fc.out
      · simp (disch := decide) only [go,phase,read_put_other]
        exact (fd.preserve _ (by simp [ScratchRegister])).trans fc.first
    obtain ⟨t,path,exit⟩ := goodRoute (w := g.key.second) (y := y) h fe (read_put _ _ _) fs
      fd.width fd.value (fd.cursor.trans fc.cur) more good.2 (Decode.pair ref next)
    exact ⟨t,((start.append fd.chain).append ce).append path,exit⟩
  · rw [if_neg good]
    obtain ⟨d,fd,next⟩ := leaf.2 good
    have ce := run116Taken h fd.safe.toFrame fd.pc fd.status (by decide)
    obtain ⟨t,path,exit⟩ := badRoute h (fd.safe.hopTo 118 128) (read_put _ _ _) (Decode.failed_second ref next)
    exact ⟨t,((start.append fd.chain).append ce).append path,exit⟩

theorem dispatch (h : Grants g) (f : Safe g m) (pc : At g m 46)
    (wire : m.regs.get? .x9 = some g.wire) (out : m.regs.get? .x19 = some g.out)
    (last : m.regs.get? .x18 = some (g.wire+g.n))
    (width : g.word m (slot g 128) = BitVec.ofNat 64 g.key.first)
    (value : g.word m (slot g 136) = BitVec.ofNat 64 x)
    (good : fits g.n g.key.first)
    (ref : Quic.Vget.reference g.input = .ok (g.key.first,x,g.input.drop g.key.first)) :
    ∃ t, Chain g m (restPlan g.key) t ∧ Exit g t := by
  let a := assign g m 48 .x5 (BitVec.ofNat 64 g.key.first)
  have ca := run46 h f.toFrame pc f.sp
  rw [width] at ca
  have fa : Safe g a := f.assignAt _ _ _ (by decide) (by decide)
  let b := assign g a 50 .x20 (BitVec.ofNat 64 x)
  have cb := run48 h fa.toFrame (read_put _ _ _) fa.sp
  rw [show g.word a (slot g 136) = BitVec.ofNat 64 x from value] at cb
  have fb : Safe g b := fa.assignAt _ _ _ (by decide) (by decide)
  let c := assign g b 54 .x10 (cursor g.key)
  have cc := run50 (x := g.wire) (y := BitVec.ofNat 64 g.key.first) h fb.toFrame (read_put _ _ _)
    (by simp (disch := decide) only [b,a,assign,phase,read_put_other,wire])
    (by simp (disch := decide) only [b,a,assign,phase,read_put_other,read_put])
  have fc : Safe g c := fb.assignAt _ _ _ (by decide) (by decide)
  let d := assign g c 56 .x11 (g.wire+g.n)
  have cd := run54 (x := g.wire+g.n) h fc.toFrame (read_put _ _ _)
    (by simp (disch := decide) only [c,b,a,assign,phase,read_put_other,last])
  have fd : Safe g d := fc.assignAt _ _ _ (by decide) (by decide)
  have src : d.regs.get? .x10 = some (cursor g.key) := by
    simp (disch := decide) only [d,c,assign,phase,read_put_other,read_put]
  have limit : d.regs.get? .x11 = some (g.wire+g.n) := by
    simp (disch := decide) only [d,assign,read_put_other,read_put]
  have start := ca.append (cb.append (cc.append cd))
  have fitsKey : fits g.key.extent g.key.first := good
  rw [restPlan,if_pos fitsKey]
  by_cases more : g.key.first < g.key.extent.toNat
  · rw [if_pos more]
    have delta : g.key.first < g.n.toNat := more
    have ce := run56Fall h fd.toFrame (read_put _ _ _) src limit (by
      rw [endNat h,cursorNat h good.2];omega)
    let e := go g d 60
    have fe : Safe g e := fd.goTo _
    have fields : Fields g x e := by
      constructor <;> simp (disch := decide) only [e,go,d,c,b,a,assign,phase,read_put,read_put_other,wire,out]
    obtain ⟨t,path,exit⟩ := second h fe (read_put _ _ _) fields
      (by simp (disch := decide) only [e,go,phase,read_put_other,src])
      (by simp (disch := decide) only [e,go,phase,read_put_other,limit]) delta ref
    exact ⟨t,(start.append ce).append path,exit⟩
  · rw [if_neg more]
    have delta : ¬ g.key.first < g.n.toNat := more
    have ce := run56Taken h fd.toFrame (read_put _ _ _) src limit (by
      rw [endNat h,cursorNat h good.2];omega)
    have len : g.input.length = g.n.toNat := by simp [Guest.input,wireBytes]
    have empty : g.input.drop g.key.first = [] := List.drop_eq_nil_of_le (by rw [len];omega)
    obtain ⟨t,path,exit⟩ := badRoute h (fd.hopTo 60 128) (read_put _ _ _)
      (Decode.failed_second ref (by rw [empty];rfl))
    exact ⟨t,(start.append ce).append path,exit⟩

theorem body (h : Grants g) : ∃ t, Chain g (saved g) (bodyPlan g.key) t ∧ Exit g t := by
  obtain ⟨a,ca,fa⟩ := initial h
  have eq : wireBytes g.n (g.read a) g.wire = g.input :=
    Decode.bytes_eq (m := g.n) (b := g.wire) (g := g.read g.s) rfl (fun _ hi => fa.safe.input h hi)
  have width : Quic.Vget.width g.n (g.read a) g.wire = g.key.first :=
    Decode.same_width (b := g.wire) (g := g.read g.s) eq
  have leaf := Leaf.invoke h fa.safe fa.args (fa.safe.count h) width eq
  by_cases good : fits g.key.extent g.key.first
  · obtain ⟨b,v,fb,ref⟩ := leaf.1 good
    have cc := run44Fall h fb.safe.toFrame fb.pc fb.status (by decide)
    let c := go g b 46
    have fc : Safe g c := fb.safe.goTo _
    have wire : c.regs.get? .x9 = some g.wire := by
      simp (disch := decide) only [c,go,phase,read_put_other]
      exact (fb.preserve _ (by simp [ScratchRegister])).trans fa.wire
    have out : c.regs.get? .x19 = some g.out := by
      simp (disch := decide) only [c,go,phase,read_put_other]
      exact (fb.preserve _ (by simp [ScratchRegister])).trans fa.out
    have last : c.regs.get? .x18 = some (g.wire+g.n) := by
      simp (disch := decide) only [c,go,phase,read_put_other]
      exact (fb.preserve _ (by simp [ScratchRegister])).trans fa.last
    obtain ⟨t,path,exit⟩ := dispatch (x := v) h fc (read_put _ _ _) wire out last fb.width fb.value good ref
    exact ⟨t,((ca.append fb.chain).append cc).append path,exit⟩
  · obtain ⟨b,fb,ref⟩ := leaf.2 good
    have cc := run44Taken h fb.safe.toFrame fb.pc fb.status (by decide)
    have fc := fb.safe.hopTo 46 156
    have status : (hop g b 46 156).regs.get? .x10 = some 2 := by
      simp (disch := decide) only [hop,go,phase,read_put_other,fb.status]
    rw [bodyPlan,restPlan,if_neg good,List.append_nil]
    exact ⟨_,(ca.append fb.chain).append cc,reject h fc (read_put _ _ _) status (Decode.failed_first ref)⟩

end Quic.V2.RISCV64
