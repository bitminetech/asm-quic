import Proofs.QuicRecordGoneDebit
import Proofs.QuicRecordGoneRISCV64Flags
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


def due (a : Invocation) := flightBytes (arena a a.initial) (req a)
def sent (a : Invocation) := packetBytes (arena a a.initial) (req a)
def remaining (a : Invocation) := subtract (due a) (sent a)

theorem flightField (a : Invocation) :
    Field (buffers a) (connection a + 2224) (flightOffset (req a)) :=
  a.input.connField 2224 (by decide) (by decide)

theorem debit_read (e : Loaded l a)
    (h : View (buffers a) (arena a s) (cleared (arena a a.initial) (req a))) :
    mappedBytes (mapping a s) (connection a + 2224) 8 = due a :=
  (prior_word h e (flightField a)).trans (prior_flight a.input.valid)

theorem half (v : Address) : (v <<< (48 : Nat)) >>> (48 : Nat) = v &&& 65535 := by
  change (v <<< (48 : Nat)) >>> (48 : Nat) = v &&& BitVec.ofNat 64 (2^16-1)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  change v.toNat * 2^48 % 2^64 / 2^48 = v.toNat &&& (2^16-1)
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem longOff (v : Address) : v + 2047 + 177 = v + 2224 := by
  rw [BitVec.add_assoc];rfl

theorem Flagged.changed {off to dst : Nat} {w : Address} {m : Bytes}
    (h : Flagged a s off m) (e : Loaded l a)
    (ok : dst = 5 ∨ dst = 31 ∨ dst = 7 ∨ dst = 28)
    (pos : At (a := a) l (regStep l.actualEntry off s dst w) to) :
    Flagged a (regStep l.actualEntry off s dst w) to m := by
  rcases ok with rfl|rfl|rfl|rfl
  all_goals
    exact ⟨⟨⟨regStep_keeps h.sp (by decide) (by decide) (by decide),pos.frame,h.saved,h.writes⟩,
      by rw [buffer_entry e];exact pos.pc,
      regStep_keeps h.base (by decide) (by decide) (by decide),
      regStep_keeps h.recPtr (by decide) (by decide) (by decide),
      regStep_keeps h.connPtr (by decide) (by decide) (by decide),
      regStep_keeps h.ack (by decide) (by decide) (by decide),h.scratch.regStep,
      regStep_keeps h.detail (by decide) (by decide) (by decide),h.view⟩,
      regStep_keeps h.flags (by decide) (by decide) (by decide)⟩

def diffTrace (p : Buffers) (c : Address) : List Event :=
  [event p 72,event p 76,event p 80,event p 84 [(.read,c+2224,8)],event p 88]

theorem diff_run (e : Loaded l a)
    (h : Flagged a s 72 (cleared (arena a a.initial) (req a))) :
    ∃ t, Steps (buffers a).entry (diffTrace (buffers a) (connection a)) s t ∧
      Flagged a t 92 (cleared (arena a a.initial) (req a)) ∧
      HasWord t 5 (sent a) ∧ HasWord t 7 (due a) ∧ HasWord t 28 (due a - sent a) := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 72 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have f := flightField a
  have scope : canRead p (connection a + 2224) 8 :=
    ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  let u := regStep l.actualEntry 72 s 5 (packed a <<< (48 : Nat))
  have left := one_slli (src := 20) (dst := 5) e pc (by decide) (by decide) (by decide)
    (packed a) h.detail 48 rfl
  have cu : At (a := a) l u 76 := left.2
  have hu := h.changed e (by decide) cu
  let v := regStep l.actualEntry 76 u 5 (sent a)
  have right := one_srli (src := 5) (dst := 5) e cu (by decide) (by decide) (by decide)
    (packed a <<< (48 : Nat)) (word_set (by decide) _) 48 rfl
  rw [show (48 : BitVec 6).toNat = 48 from rfl,half] at right
  have cv : At (a := a) l v 80 := right.2
  have hv := hu.changed e (by decide) cv
  let w := regStep l.actualEntry 80 v 31 (connection a + 2047)
  have inc := one_addi (src := 9) (dst := 31) e cv (by decide) (by decide) (by decide)
    (connection a) hv.connPtr 2047 rfl
  have cw : At (a := a) l w 84 := inc.2
  have hw := hv.changed e (by decide) cw
  let y := regStep l.actualEntry 84 w 7 (due a)
  have rd := one_load8 (src := 31) (dst := 7) e cw (by decide) (by decide) (by decide)
    (connection a + 2047) (word_set (by decide) _) 177 rfl (connection a + 2224)
    (longOff _) scope
  dsimp only at rd
  rw [debit_read e hw.view] at rd
  have cy : At (a := a) l y 88 := rd.2
  have hy := hw.changed e (by decide) cy
  have r7 : HasWord y 7 (due a) := word_set (by decide) _
  have v5 : HasWord v 5 (sent a) := word_set (by decide) _
  have r5 : HasWord y 5 (sent a) := regStep_keeps (regStep_keeps (v5) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  have sub := one_reg (n := 28) e cy (by decide) (by decide) (due a - sent a) (by
    change (execute_RTYPE (r 5) (r 7) (r 28) .SUB).run _ = _
    have fst := stage_reads l.actualEntry 88 7 _ (by decide) r7
    have snd := stage_reads l.actualEntry 88 5 _ (by decide) r5
    change (rX_bits (r 5)).run (stage l.actualEntry 88 y) = _ at snd
    simp only [execute_RTYPE,run_bind,run_pure]
    erw [fst]
    simp only [snd]
    erw [xregWrite _ 28 (by decide) _]
    rfl)
  refine ⟨_,?_,hy.changed e (by decide) sub.2,
    regStep_keeps r5 (by decide) (by decide) (by decide),
    regStep_keeps r7 (by decide) (by decide) (by decide),word_set (by decide) _⟩
  have r31 : w.regs.get? .x31 = some (connection a + 2047) := word_set (n := 31) (by decide) _
  simpa only [diffTrace,event,buffer_entry e,observe,reg,r31,Option.getD_some,
    List.cons_append,List.nil_append,longOff] using
    left.1.append (right.1.append (inc.1.append (rd.1.append sub.1)))

def clampTrace (p : Buffers) (enough : Bool) : List Event :=
  [event p 92] ++ (if enough then [] else [event p 96])

theorem clamp_run (e : Loaded l a) {m : Bytes} (h : Flagged a s 92 m)
    (amt : HasWord s 5 (sent a)) (old : HasWord s 7 (due a))
    (diff : HasWord s 28 (due a - sent a)) :
    ∃ t, Steps (buffers a).entry (clampTrace (buffers a) (decide (sent a ≤ due a))) s t ∧
      Flagged a t 98 m ∧ HasWord t 28 (remaining a) := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 92 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have br := one_branch (lhs := 7) (rhs := 5) (target := 98) e pc (by decide)
    .ge 6 (due a) (sent a) (by decide) (by decide) old amt rfl (pc_relative _ _ rfl) (by decide)
  have taken : Quic.HeapFree.RISCV64.Condition.ge.holds (due a) (sent a) =
      decide (sent a ≤ due a) := by
    apply Bool.eq_iff_iff.mpr
    simp [Quic.HeapFree.RISCV64.Condition.holds,BitVec.le_def]
  dsimp only at br
  rw [taken] at br
  by_cases enough : sent a ≤ due a
  · simp only [enough,decide_true,↓reduceIte] at br
    refine ⟨_,?_,⟨⟨⟨jump_keeps h.sp (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
      by rw [buffer_entry e]; exact br.2.pc,
      jump_keeps h.base (by decide) (by decide),jump_keeps h.recPtr (by decide) (by decide),
      jump_keeps h.connPtr (by decide) (by decide),jump_keeps h.ack (by decide) (by decide),
      h.scratch.jumpStep,jump_keeps h.detail (by decide) (by decide),h.view⟩,
      jump_keeps h.flags (by decide) (by decide)⟩,?_⟩
    · unfold clampTrace event
      rw [buffer_entry e,decide_eq_true enough];exact br.1
    · rw [remaining,subtract,if_pos enough]
      exact jump_keeps diff (by decide) (by decide)
  · simp only [enough,decide_false,Bool.false_eq_true,↓reduceIte] at br
    let u := skipStep l.actualEntry 92 s
    have hu : Flagged a u 96 m := ⟨⟨⟨skip_keeps h.sp (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
      by rw [buffer_entry e]; exact br.2.pc,
      skip_keeps h.base (by decide) (by decide),skip_keeps h.recPtr (by decide) (by decide),
      skip_keeps h.connPtr (by decide) (by decide),skip_keeps h.ack (by decide) (by decide),
      h.scratch.skipStep,skip_keeps h.detail (by decide) (by decide),h.view⟩,
      skip_keeps h.flags (by decide) (by decide)⟩
    have zero := one_addi (s := u) (off := 96) (src := 0) (dst := 28) e br.2
      (by decide) (by decide) (by decide) 0 rfl 0 rfl
    refine ⟨_,?_,hu.changed e (by decide) zero.2,?_⟩
    · unfold clampTrace event
      rw [buffer_entry e,decide_eq_false enough]
      exact br.1.append zero.1
    · rw [remaining,subtract,if_neg enough]
      exact word_set (by decide) _

def saveTrace (p : Buffers) (c : Address) : List Event :=
  [event p 98,event p 102 [(.write,c+2224,8)]]

theorem save_run (e : Loaded l a)
    (h : Flagged a s 98 (cleared (arena a a.initial) (req a)))
    (value : HasWord s 28 (remaining a)) :
    ∃ t, Steps (buffers a).entry (saveTrace (buffers a) (connection a)) s t ∧
      Flagged a t 106 (debited (arena a a.initial) (req a)) := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 98 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have f := flightField a
  have scope : canWrite p (connection a + 2224) 8 :=
    ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  let u := regStep l.actualEntry 98 s 31 (connection a + 2047)
  have inc := one_addi (src := 9) (dst := 31) e pc (by decide) (by decide) (by decide)
    (connection a) h.connPtr 2047 rfl
  have cu : At (a := a) l u 102 := inc.2
  have hu := h.changed e (by decide) cu
  have save := one_store8 (base := 31) (src := 28) e cu (by decide) (by decide) (by decide)
    (connection a + 2047) (remaining a) (connection a + 2224) (word_set (by decide) _)
    (regStep_keeps value (by decide) (by decide) (by decide)) 177 rfl (longOff _)
    scope scope.2.1
  let t := storeStep l.actualEntry 102 u (a.physical (connection a + 2224)) 8 ((remaining a).setWidth 64)
  have mem : bytes a t = written (bytes a u) (connection a + 2224) (remaining a) := by
    rw [← written_shift e f]
    apply bytes_mem_congr
    unfold t
    rw [BitVec.setWidth_eq]
    rfl
  have done := hu.toControl.store (t := t) e hu.view f _ mem
    (store_keeps hu.sp (by decide) (by decide)) save.2.frame
  have r31 : u.regs.get? .x31 = some (connection a + 2047) := word_set (n := 31) (by decide) _
  refine ⟨t,?_,⟨done.1,by rw [buffer_entry e]; exact save.2.pc,
    store_keeps hu.base (by decide) (by decide),store_keeps hu.recPtr (by decide) (by decide),
    store_keeps hu.connPtr (by decide) (by decide),store_keeps hu.ack (by decide) (by decide),hu.scratch.storeStep,
    store_keeps hu.detail (by decide) (by decide),done.2⟩,store_keeps hu.flags (by decide) (by decide)⟩
  simpa only [saveTrace,event,buffer_entry e,observe,reg,r31,Option.getD_some,
    List.cons_append,List.nil_append,longOff] using inc.1.append save.1

def debitTrace (p : Buffers) (c : Address) (enough : Bool) :=
  diffTrace p c ++ clampTrace p enough ++ saveTrace p c

theorem debit_run (e : Loaded l a)
    (h : Flagged a s 72 (cleared (arena a a.initial) (req a))) :
    ∃ t, Steps (buffers a).entry
      (debitTrace (buffers a) (connection a) (decide (sent a ≤ due a))) s t ∧
      Flagged a t 106 (debited (arena a a.initial) (req a)) := by
  obtain ⟨u,diffPath,hu,amt,old,diff⟩ := diff_run e h
  obtain ⟨v,clamp,hv,value⟩ := clamp_run e hu amt old diff
  obtain ⟨t,store,ht⟩ := save_run e hv value
  exact ⟨t,(diffPath.append clamp).append store,ht⟩

end Quic.RecordGone.RISCV64