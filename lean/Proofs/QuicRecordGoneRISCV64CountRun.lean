import Proofs.QuicRecordGoneRISCV64Counter
import Proofs.QuicRecordGoneGeometry

noncomputable section
namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


def countRead (p : Buffers) (r : Address) :=
  [event p 130 [(.read,frame p + 120,8)],event p 132,event p 134 [(.read,r,8)],event p 138]

theorem read_run (e : Loaded l a) (h : SpaceFound a s) :
    ∃ t, Steps (buffers a).entry (countRead (buffers a) (countPtr a)) s t ∧
      Ledger a t 142 (afterFlight (arena a a.initial) (req a)) ∧
      HasWord t 10 (spacePtr a) ∧ HasWord t 5 (pending a) ∧ HasWord t 6 (pending a - 1) := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 130 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have scope : canRead p (frame p + 120) 8 := by
    have hit : p.output .linuxRV = frame p + 120 := local_output p
    rw [← hit]
    exact ⟨by decide,e.geometry.output_align e.stackAligned,
      .inr (.inr (e.geometry.stack_read e.geometry.output_area))⟩
  have rd := one_load8 (src := 2) (dst := 10) e pc (by decide) (by decide) (by decide)
    (frame p) h.sp 120 rfl (frame p + 120) rfl scope
  have output : mappedBytes (mapping a s) (frame p + 120) 8 = spaceWord a :=
    (mappedWord (stackFit e.geometry (d := 120) (by decide)).2.2
      (show bytes a s = bytes a s from rfl)).trans h.result
  dsimp only at rd
  rw [output] at rd
  let u := regStep l.actualEntry 130 s 10 (spaceWord a)
  have cu : At (a := a) l u 132 := rd.2
  have form := one_add (lhs := 10) (rhs := 9) (dst := 10) e cu (by decide) (by decide)
    (by decide) (by decide) (spaceWord a) (connection a) (word_set (by decide) _)
    (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) rfl
  dsimp only at form
  rw [BitVec.add_comm (spaceWord a)] at form
  let v := regStep l.actualEntry 132 u 10 (spacePtr a)
  have cv : At (a := a) l v 134 := form.2
  have f := countField a
  have grant : canRead p (countPtr a) 8 := ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  have ptr : HasWord v 10 (spacePtr a) := word_set (by decide) _
  have load := one_load8 (src := 10) (dst := 5) e cv (by decide) (by decide) (by decide)
    (spacePtr a) ptr 488 rfl (countPtr a) rfl grant
  dsimp only at load
  have value : mappedBytes (mapping a v) (countPtr a) 8 = pending a :=
    (prior_word (s := v) h.view e f).trans (prior_count a.input.valid)
  rw [value] at load
  let w := regStep l.actualEntry 134 v 5 (pending a)
  have cw : At (a := a) l w 138 := load.2
  have old : HasWord w 5 (pending a) := word_set (by decide) _
  have sub := one_addi (src := 5) (dst := 6) e cw (by decide) (by decide) (by decide)
    (pending a) old (-1) rfl
  rw [show sign_extend (m := 64) (-1 : BitVec 12) = -(1 : Address) from rfl,
    ← BitVec.sub_eq_add_neg] at sub
  let t := regStep l.actualEntry 138 w 6 (pending a-1)
  have c : Control a t := ⟨regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),sub.2.frame,h.saved,h.writes⟩
  refine ⟨t,?_,⟨c,by rw [buffer_entry e];exact sub.2.pc,
    regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.recPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.ack) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    h.scratch.regStep.regStep.regStep.regStep,regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.detail) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),h.view⟩,
    regStep_keeps (regStep_keeps (ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),regStep_keeps (old) (by decide) (by decide) (by decide),word_set (by decide) _⟩
  have x : s.regs.get? .x2 = some (frame p) := h.sp
  have y : v.regs.get? .x10 = some (spacePtr a) := ptr
  unfold countRead event
  rw [buffer_entry e]
  simpa only [countPtr,observe,reg,x,y,Option.getD_some,List.cons_append,List.nil_append] using
    rd.1.append (form.1.append (load.1.append sub.1))

def countTrace (p : Buffers) (r : Address) (nonzero : Bool) :=
  countRead p r ++ [event p 142] ++ (if nonzero then [] else [event p 146]) ++
    [event p 148 [(.write,r,8)]]

theorem write_count (e : Loaded l a)
    (h : Ledger a s 148 (afterFlight (arena a a.initial) (req a)))
    (ptr : HasWord s 10 (spacePtr a)) (value : HasWord s 6 (reduced a)) :
    ∃ t, Steps (buffers a).entry [event (buffers a) 148 [(.write,countPtr a,8)]] s t ∧
      Ledger a t 152 (counted a) := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 148 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have f := countField a
  have grant : canWrite p (countPtr a) 8 :=
    ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  have save := one_store8 (base := 10) (src := 6) e pc (by decide) (by decide) (by decide)
    (spacePtr a) (reduced a) (countPtr a) ptr value 488 rfl rfl grant grant.2.1
  let t := storeStep l.actualEntry 148 s (a.physical (countPtr a)) 8 ((reduced a).setWidth 64)
  have mem : bytes a t = written (bytes a s) (countPtr a) (reduced a) :=
    storeBytes e (f.valid e.geometry) grant 148 (reduced a) rfl
  have done := h.toControl.store (t := t) e h.view f _ mem (store_keeps h.sp (by decide) (by decide)) save.2.frame
  refine ⟨t,?_,done.1,by rw [buffer_entry e];exact save.2.pc,
    store_keeps h.base (by decide) (by decide),store_keeps h.recPtr (by decide) (by decide),
    store_keeps h.connPtr (by decide) (by decide),store_keeps h.ack (by decide) (by decide),h.scratch.storeStep,store_keeps h.detail (by decide) (by decide),done.2⟩
  have x : s.regs.get? .x10 = some (spacePtr a) := ptr
  simpa only [countPtr,event,buffer_entry e,observe,reg,x,Option.getD_some] using save.1

theorem choose_count (e : Loaded l a)
    (h : Ledger a s 142 (afterFlight (arena a a.initial) (req a)))
    (ptr : HasWord s 10 (spacePtr a)) (old : HasWord s 5 (pending a))
    (dec : HasWord s 6 (pending a-1)) :
    ∃ t, Steps (buffers a).entry
      ([event (buffers a) 142] ++ (if pending a ≠ 0 then [] else [event (buffers a) 146]) ++
        [event (buffers a) 148 [(.write,countPtr a,8)]]) s t ∧ Ledger a t 152 (counted a) := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 142 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have br := one_branch (lhs := 5) (rhs := 0) (target := 148) e pc (by decide)
    .ne 6 (pending a) 0 (by decide) (by decide) old rfl rfl (pc_relative _ _ rfl) (by decide)
  dsimp only [Quic.HeapFree.RISCV64.Condition.holds] at br
  by_cases nz : pending a ≠ 0
  · rw [if_pos (decide_eq_true nz),if_pos (decide_eq_true nz)] at br
    let u := jumpStep l.actualEntry 142 s (address l.actualEntry 148)
    have hu : Ledger a u 148 (afterFlight (arena a a.initial) (req a)) :=
      ⟨⟨jump_keeps h.sp (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
      by rw [buffer_entry e]; exact br.2.pc,
      jump_keeps h.base (by decide) (by decide),jump_keeps h.recPtr (by decide) (by decide),
      jump_keeps h.connPtr (by decide) (by decide),jump_keeps h.ack (by decide) (by decide),
      h.scratch.jumpStep,jump_keeps h.detail (by decide) (by decide),h.view⟩
    have val : HasWord u 6 (reduced a) := by
      rw [reduced_eq,if_neg nz]
      exact jump_keeps dec (by decide) (by decide)
    obtain ⟨t,last,ht⟩ := write_count e hu (jump_keeps ptr (by decide) (by decide)) val
    refine ⟨t,?_,ht⟩
    have first : Steps p.entry [event p 142] s u := by unfold event;rw [base];exact br.1
    rw [if_pos nz,List.append_nil]
    exact first.append last
  · have z : pending a = 0 := Decidable.byContradiction nz
    rw [if_neg (fun h => nz (of_decide_eq_true h)),if_neg (fun h => nz (of_decide_eq_true h))] at br
    let u := skipStep l.actualEntry 142 s
    have hu : Ledger a u 146 (afterFlight (arena a a.initial) (req a)) :=
      ⟨⟨skip_keeps h.sp (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
      by rw [buffer_entry e]; exact br.2.pc,
      skip_keeps h.base (by decide) (by decide),skip_keeps h.recPtr (by decide) (by decide),
      skip_keeps h.connPtr (by decide) (by decide),skip_keeps h.ack (by decide) (by decide),
      h.scratch.skipStep,skip_keeps h.detail (by decide) (by decide),h.view⟩
    have zero := one_addi (s := u) (off := 146) (src := 0) (dst := 6) e br.2
      (by decide) (by decide) (by decide) 0 rfl 0 rfl
    let v := regStep l.actualEntry 146 u 6 0
    have hv : Ledger a v 148 (afterFlight (arena a a.initial) (req a)) :=
      ⟨⟨regStep_keeps (hu.sp) (by decide) (by decide) (by decide),zero.2.frame,hu.saved,hu.writes⟩,
        by rw [buffer_entry e];exact zero.2.pc,
        regStep_keeps (hu.base) (by decide) (by decide) (by decide),regStep_keeps (hu.recPtr) (by decide) (by decide) (by decide),
        regStep_keeps (hu.connPtr) (by decide) (by decide) (by decide),regStep_keeps (hu.ack) (by decide) (by decide) (by decide),
        hu.scratch.regStep,regStep_keeps (hu.detail) (by decide) (by decide) (by decide),hu.view⟩
    have val : HasWord v 6 (reduced a) := by rw [reduced_eq,if_pos z];exact word_set (by decide) _
    obtain ⟨t,last,ht⟩ := write_count e hv
      (regStep_keeps (skip_keeps ptr (by decide) (by decide)) (by decide) (by decide) (by decide)) val
    have first : Steps p.entry ([event p 142] ++ [event p 146]) s v := by
      unfold event;rw [base];exact br.1.append zero.1
    rw [if_neg nz]
    exact ⟨t,first.append last,ht⟩

theorem count_run (e : Loaded l a) (h : SpaceFound a s) :
    ∃ t, Steps (buffers a).entry
      (countTrace (buffers a) (countPtr a) (decide (pending a ≠ 0))) s t ∧
      Ledger a t 152 (counted a) := by
  obtain ⟨u,path,hu,ptr,old,dec⟩ := read_run e h
  obtain ⟨t,tail,done⟩ := choose_count e hu ptr old dec
  refine ⟨t,?_,done⟩
  simpa only [countTrace,List.append_assoc,decide_eq_true_eq] using path.append tail

end Quic.RecordGone.RISCV64