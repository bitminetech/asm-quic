import Proofs.QuicLookupRISCV64Memory

noncomputable section
namespace Quic.Lookup.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Obs Agrees Inputs)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
set_option maxRecDepth 28000
set_option maxHeartbeats 3000000
variable {k : TableKind} {s t : RAMMachine}

theorem dst (c : Call k) : canWrite c.g.d.b c.g.d.b.output :=
  ⟨c.g.d.valid.aligned.2.1,.inl ⟨Nat.le_refl _,Nat.le_refl _⟩⟩

theorem separate (c : Call k) (i : Nat) (hi : i < 8) :
    ¬ childFootprint c.g (atByte (c.g.physical c.g.d.b.output) i).toNat := by
  rw [← c.grants.writeLinear _ (dst c) i hi]
  rintro (bad | ⟨q,inFrame,eq⟩)
  · exact c.grants.writesApart _ (dst c) i hi bad
  have addr := c.grants.writeInjective _ (dst c) q i hi (BitVec.eq_of_toNat_eq eq)
  exact c.g.d.valid.writeSep.2.2 _ (c.g.d.outputByte hi)
    (c.g.d.frameIn.sub (addr.symm ▸ inFrame))

theorem targetEq (c : Call k) : c.g.d.b.target = Slot.Registered.linkedEntry .linuxRV := by
  rw [← c.g.d.target,c.g.d.ch.entryIdentity,c.g.d.callee,c.g.d.ch.elfFixed (Or.inr (Or.inr rfl))]
  decide +kernel

theorem childContext (c : Call k) (st : stable c.g s) :
    Slot.RISCV64.FetchContext (mapping c.g s) s c.g.d.b.target (childFootprint c.g)
      (scope c.g.d.b) := by
  obtain ⟨misa,env,menv,priv,_⟩ := c.grants.controls _ st
  refine ⟨c.grants.ordinary _ st,misa,env,menv,priv,?_⟩
  intro i
  let off := (Slot.RISCV64.siteAt i).1
  have facts : ∀ j : Fin Slot.RISCV64.decodedSites.length,
      let n := (Slot.RISCV64.siteAt j).1
      n < 64 ∧ n ∈ (Slot.Registered.retireSites .linuxRV).map Prod.fst ∧
      Sail.BitVec.access (Slot.RISCV64.sitePC (Slot.Registered.linkedEntry .linuxRV) n) 0 = 0#1 := by
    decide +kernel
  obtain ⟨bound,site,even⟩ := facts i
  exact ⟨by rw [targetEq c];exact even,⟨off,bound,.inl rfl,.inr rfl⟩,
    ⟨off,bound,.inl rfl,.inl rfl⟩,⟨off,bound,.inr rfl,.inl rfl⟩,
    c.grants.childFetch _ st off site⟩

theorem grant (c : Call k) (st : stable c.g s) {a n} (rd : canRead c.g.d.b a n) :
    Slot.RISCV64.ReadGrant (mapping c.g s) s (scope c.g.d.b) a n :=
  ⟨rd,(c.grants.loads _ st _ _ rd).1,(c.grants.loads _ st _ _ rd).2.1,rd.2.1⟩

theorem reads (c : Call k) (st : stable c.g s)
    (word : mappedBytes (mapping c.g s) c.g.d.b.low 8 = c.g.d.v.stride)
    (yes : Slot.RISCV64.InRange (mapping c.g s) (args c.g)) :
    let a := Slot.RISCV64.candidateAddr (mapping c.g s) (args c.g)
    canRead c.g.d.b a 4 ∧ canRead c.g.d.b (a+4) 4 := by
  let a := Slot.RISCV64.candidateAddr (mapping c.g s) (args c.g)
  obtain ⟨fit,aligned⟩ := innerBound c.g.d (viewAgrees c st word) yes
  change Within ⟨a,8⟩ c.g.d.b.ram at fit
  change a.toNat % 8 = 0 at aligned
  simp only [Within,Region.Valid] at fit
  have plus : (a+4).toNat = a.toNat + 4 := disp (base := a) (n := 4) (by omega)
  change canRead c.g.d.b a 4 ∧ canRead c.g.d.b (a+4) 4
  exact ⟨⟨.inl rfl,by omega,.inl (by unfold inside;omega)⟩,
    ⟨.inl rfl,by omega,.inl (by unfold inside;omega)⟩⟩

structure Launched (c : Call k) (s : RAMMachine) : Prop where
  stableRAM : stable c.g s
  pc : s.regs.get? .PC = some c.g.d.b.target
  link : s.regs.get? .x1 = some (c.g.d.b.resume .linuxRV k)
  sp : s.regs.get? .x2 = some c.g.d.b.low
  table : s.regs.get? .x10 = some (c.g.d.b.table k)
  count : s.regs.get? .x11 = some (c.g.d.b.count k)
  stride : s.regs.get? .x12 = some (c.g.d.b.stride .linuxRV)
  handle : s.regs.get? .x13 = some c.g.d.b.handle
  state : s.regs.get? .x14 = some c.g.d.b.state
  output : s.regs.get? .x15 = some c.g.d.b.output
  word : mappedBytes (mapping c.g s) c.g.d.b.low 8 = c.g.d.v.stride

theorem admit (c : Call k) (h : Launched c s) : Admitted c s := by
  have st := h.stableRAM
  have dest : c.g.d.b.target.toNat % 4 = 0 := by rw [targetEq c];decide +kernel
  have ea : Sail.BitVec.access (c.g.d.b.resume .linuxRV k) 0 = 0#1 := by
    unfold Buffers.resume Buffers.branch
    rw [← c.g.d.pc,c.g.d.l.entryIdentity,c.g.d.origin,c.g.d.l.elfFixed (Or.inr (Or.inr rfl))]
    cases k <;> decide +kernel
  refine ⟨⟨?_,c.g.d.target.symm,dest,h.sp,?_,?_⟩,rfl,viewAgrees c st h.word⟩
  · refine ⟨childContext c st,c.grants.protectedWrite _ st,separate c,h.link,ea,h.pc,h.table,h.count,h.stride,
      h.handle,h.state,h.output,?_,?_,?_,?_,?_,?_,(dst c).1,c.grants.stores _ st _ (dst c)⟩
    · exact grant c st ⟨.inr rfl,c.g.d.tableWord.2,.inl c.g.d.tableWord.1.2⟩
    · exact grant c st ⟨.inr rfl,c.g.d.countWord.2,.inl c.g.d.countWord.1.2⟩
    · exact grant c st ⟨.inr rfl,c.g.d.strideWord.2,.inr (.inr c.g.d.strideWord.1.2)⟩
    · exact grant c st ⟨.inr rfl,c.g.d.valid.aligned.1,.inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)⟩
    · exact fun yes => grant c st (reads c st h.word yes).1
    · exact fun yes _ => grant c st (reads c st h.word yes).2
  · change c.g.d.b.resume .linuxRV k = _
    rw [c.g.d.branchPC];rfl
  · have fp : c.g.d.b.fp .linuxRV = c.g.d.b.low := by
      change c.g.d.b.low+0 = _;simp
    have text : Holds (mapping c.g s).byteAt c.g.d.b.entry (Linked.image .linuxRV k) := by
      intro i hi
      have v := c.g.d.imageIn.sub (member c.g.d.imageIn.1 hi)
      rw [byteEq c st (r := c.g.d.b.code .linuxRV k) (by simp) v]
      simpa only [Linked.text,List.getElem_append_left hi] using
        c.grants.image.caller i (by simp only [Linked.text,List.length_append];omega)
    have z := c.g.d.linked _ (fun base n => ∀ i, i < n →
      (mapping c.g s).executable (base + BitVec.ofNat 64 i)) text
      (fun i hi => (c.g.d.valid.code (c.g.d.b.code .linuxRV k) (by simp)).2.2.2.2.2 _
        (c.g.d.imageIn.sub (member c.g.d.imageIn.1 hi)))
    rw [fp] at z
    exact z

end Quic.Lookup.RVBody
