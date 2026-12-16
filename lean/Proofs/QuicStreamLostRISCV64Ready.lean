import Proofs.RISCV64ResidentWord
import Proofs.QuicHeapFreeRISCV64Fetch
import Proofs.QuicStreamLostRISCV64First
import Proofs.QuicHeapAllocRISCV64Bytes
import Proofs.QuicHeapFreeRISCV64Memory
import Proofs.QuicCloseTimerRISCV64Prefix
noncomputable section
namespace Quic.StreamLoss.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

open Quic.HistoryReserve.Registered (putOther)
open Quic.CrxTouches.Registered (Obs)
theorem stable.extend {g : Guest} (h : stable g s) (more : ResidentFrame g.footprint s t) :
    stable g t := by
  refine ⟨fun r nr ns => (h.1 r nr ns).trans (more.1 r ?_),
    (fun i hi => (h.2 i hi).trans (more.2 i hi)), h.retains.trans more.retains⟩
  simp only [scratch,List.mem_cons,List.not_mem_nil,or_false] at nr
  unfold ScratchRegister
  simp only [not_or] at nr ⊢
  exact ⟨nr.1,nr.2.1,nr.2.2.1,nr.2.2.2.1,nr.2.2.2.2.1,nr.2.2.2.2.2.1,
    nr.2.2.2.2.2.2.1,nr.2.2.2.2.2.2.2.1,nr.2.2.2.2.2.2.2.2.1,nr.2.2.2.2.2.2.2.2.2.1,
    nr.2.2.2.2.2.2.2.2.2.2.1,nr.2.2.2.2.2.2.2.2.2.2.2.1,nr.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

def outside (g : Guest) (i : Nat) :=
  ∀ v, (g.d.b.ram.Contains v ∨ (frame g.d.b).Contains v) → i ≠ (g.physical v).toNat

def protectedBytes (g : Guest) (i : Nat) := g.footprint i ∨ outside g i

theorem restrictFrame {g : Guest} (h : ResidentFrame (protectedBytes g) s t) :
    ResidentFrame g.footprint s t :=
  ⟨h.1,(fun i h' => h.2 i (Or.inl h')),h.retains⟩

theorem protectedStore (c : Call) (v : Address) (w : Nat) (h : canWrite c.g.d.b v w) :
    ∀ i < w, ¬ protectedBytes c.g (c.g.physical (v + BitVec.ofNat 64 i)).toNat := by
  intro i hi bad
  rcases bad with code | apart
  · exact c.loaded.writesApart _ _ h i hi code
  · have frameOk : (frame c.g.d.b).Valid := c.g.d.valid.frame
    exact apart _ (h.2.2.imp (fun fit => HeapAlloc.Registered.offset_in c.g.d.valid.state fit hi)
      (fun fit => HeapAlloc.Registered.offset_in frameOk fit hi)) rfl

open Quic.HeapAlloc.RISCV64 (patch patch_outside toLE_shift)
attribute [local irreducible] readLE

theorem readView (c : Call) (s : RAMMachine) (v : Address) (w : Nat) (fit : v.toNat + w ≤ 2^64) :
    readLE (mappedBytesView c.g.physical s) v.toNat w = (mappedBytes (mapping c.g s) v w).toNat :=
  HeapAlloc.RISCV64.readLE_mapped ⟨s,352,c.g.physical,protectedBytes c.g⟩ s v w fit

private theorem patch_byte (s : RAMMachine) (v : Address) (w : Nat) (data : BitVec (8 * w))
    (small : w ≤ 8) (i : Nat) (hi : i < w) :
    (patch s v w data).mem[(v + BitVec.ofNat 64 i).toNat]? =
      some ((data >>> (8 * i)).setWidth 8) := by
  let step := fun m j => patchRAM m (v + BitVec.ofNat 64 j) ((data >>> (8 * j)).setWidth 8)
  let q := (v + BitVec.ofNat 64 i).toNat
  have apart (j : Nat) (hj : j < w) (neq : i ≠ j) : q ≠ (v + BitVec.ofNat 64 j).toNat := by
    intro eq
    unfold q at eq
    have jl : j < 2^64 := by omega
    have il : i < 2^64 := by omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt jl, Nat.mod_eq_of_lt il] at eq
    have bound := v.isLt
    omega
  have keep (xs : List Nat) (m : RAMMachine) (h : ∀ j ∈ xs, j < w ∧ i ≠ j) :
      (xs.foldl step m).mem[q]? = m.mem[q]? := by
    induction xs generalizing m with
    | nil => rfl
    | cons j xs ih =>
      rw [List.foldl_cons, ih _ (fun k hk => h k (List.mem_cons_of_mem j hk))]
      obtain ⟨lim, ne⟩ := h j (by simp)
      exact patchRAM_outside _ _ _ _ (apart j lim ne)
  have loop (xs : List Nat) (m : RAMMachine) (nd : xs.Nodup)
      (h : ∀ j ∈ xs, j < w) (hit : i ∈ xs) :
      (xs.foldl step m).mem[q]? = some ((data >>> (8 * i)).setWidth 8) := by
    induction xs generalizing m with
    | nil => simp at hit
    | cons j xs ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hit with rfl | tail
      · rw [keep _ _ (fun k hk => ⟨h k (List.mem_cons_of_mem i hk), fun eq =>
            (List.nodup_cons.mp nd).1 (eq ▸ hk)⟩)]
        exact patchRAM_at _ _ _
      · exact ih _ (List.nodup_cons.mp nd).2 (fun k hk => h k (List.mem_cons_of_mem j hk)) tail
  exact loop _ _ List.nodup_range (fun j hj => List.mem_range.mp hj) (List.mem_range.mpr hi)

theorem putView (c : Call) (s : RAMMachine) (v x : Address)
    (fit : v.toNat + 8 ≤ 2^64) (wr : canWrite c.g.d.b v 8) :
    mappedBytesView c.g.physical (patch s (c.g.physical v) 8 x) =
      HistoryReserve.Registered.put (mappedBytesView c.g.physical s) v x.toNat := by
  funext q
  by_cases hit : v.toNat ≤ q ∧ q < v.toNat + 8
  · have bound : q < 2^64 := by omega
    have idx : q - v.toNat < 8 := by omega
    have eq : v + BitVec.ofNat 64 (q - v.toNat) = BitVec.ofNat 64 q := by
      conv => lhs; lhs; rw [← show BitVec.ofNat 64 v.toNat = v by simp]
      rw [← BitVec.ofNat_add, Nat.add_sub_of_le hit.1]
    unfold HistoryReserve.Registered.put HeapAlloc.Write.apply mappedBytesView mappedRead
    rw [if_pos hit,if_pos bound,← eq,c.loaded.writeLinear _ _ wr _ idx,
      patch_byte _ _ _ _ (by decide : 8 ≤ 8) _ idx]
    exact (toLE_shift 8 64 x _ idx).symm
  · rw [putOther hit]
    unfold mappedBytesView mappedRead
    by_cases bound : q < 2^64
    · rw [if_pos bound,if_pos bound,patch_outside]
      intro i hi eq
      rw [← c.loaded.writeLinear _ _ wr _ hi] at eq
      have e := c.loaded.writeInjective _ _ _ wr _ hi (BitVec.eq_of_toNat_eq eq.symm)
      have nat := congrArg BitVec.toNat e
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at nat
      omega
    · rw [if_neg bound,if_neg bound]

def savedValue (s : RAMMachine) : Nat → Address
  | 0 => reg s .x1
  | 1 => reg s .x8
  | 2 => reg s .x9
  | 3 => reg s .x18
  | 4 => reg s .x19
  | 5 => reg s .x20
  | 6 => reg s .x21
  | 7 => reg s .x22
  | 8 => reg s .x23
  | 9 => reg s .x24
  | 10 => reg s .x25
  | 11 => reg s .x26
  | _ => reg s .x27

abbrev View (c : Call) (data : Bytes) (n : Nat) (s : RAMMachine) :=
  MemoryView c.g.d (savedValue c.g.s) data n (mappedBytesView c.g.physical s)

structure Ready (c : Call) (data : Bytes) (s : RAMMachine) : Prop where
  view : View c data 13 s
  stable : stable c.g s
  frame : Frame c s
  sp : s.regs.get? .x2 = some (RVBody.frame c.g.d.b).base

def At (c : Call) (data : Bytes) (i : Nat) (s : RAMMachine) :=
  Ready c data s ∧ s.regs.get? .PC = some (Offset c.g.d.b.entry i)

open HeapAlloc.RISCV64 (patch patch_outside)

theorem patchControl (c : Call) (s : RAMMachine) (v x : Address)
    (wr : canWrite c.g.d.b v 8) :
    ResidentFrame (protectedBytes c.g) s (patch s (c.g.physical v) 8 x) := by
  refine ⟨?_,?_,RetainsRAM.patchWordRAM s (c.g.physical v) x⟩
  · intro r _
    have same : (patch s (c.g.physical v) 8 x).regs = s.regs := rfl
    rw [same]
  · intro i hi
    symm
    apply patch_outside
    intro j hj eq
    have bad := protectedStore c v 8 wr j hj
    rw [c.loaded.writeLinear v 8 wr j hj,← eq] at bad
    exact bad hi

theorem Frame.extend (f : Frame c s) (more : ResidentFrame (protectedBytes c.g) s t) :
    Frame c t := fun i hi => (more.2 i (Or.inr hi)).symm.trans (f _ hi)

variable {data : Bytes} {n : Nat}

theorem View.saved (h : View c data n s) {j : Nat} (small : j < n) :
    mappedBytes (mapping c.g s) (savedAt c.g.d j) 8 = savedValue c.g.s j := by
  apply BitVec.eq_of_toNat_eq
  rw [← readView c s _ 8 (savedFits c.g.d (Nat.lt_of_lt_of_le small h.bound)),h.stack _ small]

abbrev setReg := Quic.RISCV64.LinuxRAM.put

theorem retire_mapped (exec : instruction → SailM ExecutionResult) (mapping : LinuxMapping)
    (s after : RAMMachine) (pc next : Address) (site : Site) (inside : site ∈ sites)
    (atPC : s.regs.get? .PC = some pc) (aligned : Sail.BitVec.access pc 0 = 0#1)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (granules : InitialFetchGranules mapping s pc (halfword site.offset) (halfword (site.offset+2)))
    (effect : (exec site.decoded).run (setReg s .nextPC (pc + if isRVC (halfword site.offset) then 2 else 4)) =
      .ok (.Retire_Success ()) after)
    (atNext : after.regs.get? .nextPC = some next) :
    (retireFetched exec).run s = .ok true (setReg after .PC next) := by
  have fetched := fetch_from_mapping _ _ _ atPC aligned zca (initialFetchGranules_to_fetchGranules granules)
  have decoded := decode_equal s site inside zca landing
  unfold decode at decoded
  cases c : isRVC (halfword site.offset)
  · simp only [c,Bool.false_eq_true,if_false] at fetched decoded effect
    exact retire_base exec _ _ _ _ atPC fetched decoded effect atNext
  · simp only [c,if_true] at fetched decoded effect
    exact retire_compressed exec _ _ _ _ atPC fetched decoded effect atNext

theorem alignedCode (c : Call) {i : Nat} (hi : i ∈ Quic.StreamLost.Linked.rvOffsets) :
    Sail.BitVec.access (Offset c.g.d.b.entry i) 0 = 0#1 := by
  have h := c.g.d.loaded
  rw [← h.pc,c.g.d.load.entryIdentity,h.origin,c.g.d.load.elfFixed (Or.inr (Or.inr rfl))]
  have ok : Quic.StreamLost.Linked.rvOffsets.all (fun j =>
      decide (Sail.BitVec.access (Offset (Quic.StreamLost.Linked.entry .linuxRV + 0) j) 0 = 0#1)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok i hi)

def phase (c : Call) (s : RAMMachine) (i : Nat) :=
  setReg s .nextPC (Offset c.g.d.b.entry i)

open Quic.HeapFree.RISCV64 (PresentAfter present_put)

structure Tracked (c : Call) (s : RAMMachine) (es : List Event) (t : RAMMachine) : Prop where
  route : Route c s es t
  present : PresentAfter s t

theorem Tracked.append {xs ys} (h : Tracked c s xs u) (k : Tracked c u ys t) :
    Tracked c s (xs ++ ys) t :=
  ⟨h.route.append k.route,h.present.trans k.present⟩

theorem phase_present (c : Call) (s : RAMMachine) (n : Nat) :
    PresentAfter s (phase c s n) := present_put _ _ _

theorem store_present (c : Call) (s : RAMMachine) (n : Nat)
    {t : RAMMachine} (eq : t.regs = (phase c s n).regs) : PresentAfter s t := by
  intro r h
  rw [eq]
  exact phase_present c s n r h

theorem tick {i : Nat} {e : HeapFree.Registered.Event}
    (present : PresentAfter s t) (j : Nat) (hj : j < sites.length) (off : sites[j].offset = i)
    (site : i ∈ Quic.StreamLost.Linked.rvOffsets)
    (pc : s.regs.get? .PC = some (Offset c.g.d.b.entry i)) (st : stable c.g s)
    (fall : Nat) (inc : i + (if isRVC (halfword i) then 2 else 4) = fall)
    (dest : Address)
    (obs : observe (Offset c.g.d.b.entry i) i s = e) (safe : Safe c.g.d.b e)
    (step : (executeBody sites[j].decoded).run (phase c s fall) = .ok (.Retire_Success ()) t)
    (next : t.regs.get? .nextPC = some dest) :
    Tracked c s [.caller e] (setReg t .PC dest) := by
  subst e
  have grant := c.loaded.wrapperFetch _ st i site
  obtain ⟨_,zca,lpad⟩ := c.loaded.live _ st
  refine ⟨.one site pc ?_ safe,present.trans (present_put _ _ _)⟩
  apply retire_mapped executeBody (mapping c.g s) s t _ _ _ (List.getElem_mem hj) pc
    (alignedCode c site) zca lpad _ _ next
  · rw [off];exact grant
  · rw [off]
    rw [← inc] at step
    unfold phase Offset at step
    unfold Offset
    cases test : isRVC (halfword i) <;>
      simp only [test,Bool.false_eq_true,if_false,if_true,BitVec.ofNat_add,BitVec.add_assoc] at step ⊢ <;>
      exact step

theorem Tracked.cons {head : Event} {tail} (step : Tracked c s [head] u) (after : Tracked c u tail t) :
    Tracked c s (head::tail) t := .append step after

theorem stable.set {g : Guest} (h : stable g s) (r : Register) (v : RegisterType r)
    (changed : scratch r ∨ r ∈ saved) : stable g (setReg s r v) := by
  refine ⟨fun q nq ns => (h.1 q nq ns).trans (read_put_other _ _ _ _ ?_).symm,h.2,h.retains⟩
  exact fun eq => changed.elim (fun bad => nq (eq.symm ▸ bad)) (fun bad => ns (eq.symm ▸ bad))

theorem slotWithin (d : Data .linuxRV) {i : Nat} (h : i+8 ≤ stackLimit .linuxRV) :
    inside (frame d.b) (slot d.b .linuxRV i) 8 :=
  HeapAlloc.Registered.inside_offset d.valid.frame (w := 8) h (by decide)

theorem saveAddr (c : Call) (j : Nat) :
    savedAt c.g.d j = Offset (frame c.g.d.b).base (8*j) := rfl

theorem stackRead (c : Call) {j : Nat} (hj : j < 13) :
    canRead c.g.d.b (savedAt c.g.d j) 8 := by
  have top : 8*j+8 ≤ stackLimit .linuxRV := by change _ ≤ 144;omega
  exact ⟨.inr rfl, slotAlign c.g.d (i := 8*j) (by omega) (by omega),
    .inr (.inr (slotWithin c.g.d top))⟩

end Quic.StreamLoss.RVBody
