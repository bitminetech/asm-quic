import Proofs.QuicRangesAddARM64Bytes

namespace Quic.RangesAdd.ARM64

open Arm64 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load Profile)

def publicReadLimit (memory : ByteMemory) (l : Layout) : Nat :=
  let capacity := (requestAt memory l.request.toNat).capacity
  let count := RangesRemove.count memory l.list.toNat
  if (capacity = 4 ∨ capacity = 6) ∧ count ≤ capacity then
    RangesRemove.listSize count
  else 8

def rowAllows (read : Word → Nat → Bool) (base : Word) (limit : Nat) : Prop :=
  ∀ i width, 8 ≤ i → i + width ≤ limit → read (base + BitVec.ofNat 64 i) width = true

/-- The candidate execution only needs read access to the header count, active rows, and request. -/
structure ReadAdmitted (p : Profile) (load : Load p) (s : State) : Prop where
  linked : Linked p load (memoryBytes s.mem) (layout load s)
  pc : s.pc = load.actualEntry
  live : s.status = .Running
  image : HasImage load.actualEntry s.mem
  header : s.mem.canRead (reg s 0) 1 = true
  rows : rowAllows s.mem.canRead (reg s 0) (publicReadLimit (memoryBytes s.mem) (layout load s))
  listWrite : regionAllows s.mem.canWrite (listLoan (memoryBytes s.mem) (layout load s))
  params : regionAllows s.mem.canRead (requestLoan (layout load s))
  continuation : reg s 30 = (layout load s).continuation
  continuationAligned : (layout load s).continuation.toNat % 4 = 0

def ReadEntered (os : OS) (load : Load os.profile) (s : State) : Prop :=
  ReadAdmitted os.profile load s ∧ Loans os.profile image (memoryBytes s.mem) (layout load s)

theorem publicReadLimit_valid {memory : ByteMemory} {l : Layout}
    (cap : RangesRemove.supportedCapacity (requestAt memory l.request.toNat).capacity)
    (count : RangesRemove.count memory l.list.toNat ≤ (requestAt memory l.request.toNat).capacity) :
    publicReadLimit memory l = RangesRemove.listSize (RangesRemove.count memory l.list.toNat) := by
  unfold publicReadLimit
  exact if_pos (And.intro cap count)

theorem publicReadLimit_invalid {memory : ByteMemory} {l : Layout}
    (invalid : ¬ (RangesRemove.supportedCapacity (requestAt memory l.request.toNat).capacity ∧
      RangesRemove.count memory l.list.toNat ≤ (requestAt memory l.request.toNat).capacity)) :
    publicReadLimit memory l = 8 := by
  unfold publicReadLimit
  exact if_neg invalid

theorem publicReadLimit_bound (memory : ByteMemory) (l : Layout) :
    publicReadLimit memory l ≤ listBytes memory l := by
  unfold publicReadLimit listBytes
  dsimp only
  let cap := (requestAt memory l.request.toNat).capacity
  let count := RangesRemove.count memory l.list.toNat
  change (if (cap = 4 ∨ cap = 6) ∧ count ≤ cap then RangesRemove.listSize count else 8) ≤
    (if cap = 4 ∨ cap = 6 then RangesRemove.listSize cap else 8)
  by_cases supported : cap = 4 ∨ cap = 6
  · rw [if_pos supported]
    by_cases fits : count ≤ cap
    · rw [if_pos ⟨supported, fits⟩]
      unfold RangesRemove.listSize
      omega
    · rw [if_neg (fun h => fits h.2)]
      unfold RangesRemove.listSize
      omega
  · rw [if_neg supported, if_neg (fun h => supported h.1)]
    exact Nat.le_refl _

private theorem list_has_header (m : ByteMemory) (l : Layout) :
    1 ≤ listBytes m l := by
  unfold listBytes
  dsimp only
  split
  · unfold RangesRemove.listSize
    omega
  · omega

private theorem region_header (read : Word → Nat → Bool) (r : Region)
    (fit : 1 ≤ r.size) (allow : regionAllows read r) : read r.base 1 = true := by
  have header := allow 0 1 fit
  change read (r.base + 0#64) 1 = true at header
  rwa [BitVec.add_zero] at header

attribute [local irreducible] listBytes

theorem read_entered (os : OS) (load : Load os.profile) (s : State)
    (entered : Entered (registered os) load s) : ReadEntered os load s := by
  obtain ⟨admitted, loans⟩ := entered
  change Admitted os.profile load s at admitted
  refine ⟨⟨admitted.linked, admitted.pc, admitted.live, admitted.image, ?_, ?_,
    admitted.listWrite, admitted.params, admitted.continuation, admitted.continuationAligned⟩, loans⟩
  · exact region_header s.mem.canRead (listLoan (memoryBytes s.mem) (layout load s))
      (list_has_header (memoryBytes s.mem) (layout load s)) admitted.listRead
  · intro i width _ bound
    have limit := publicReadLimit_bound (memoryBytes s.mem) (layout load s)
    have fits : i + width ≤ listBytes (memoryBytes s.mem) (layout load s) := Nat.le_trans bound limit
    exact admitted.listRead i width fits

end Quic.RangesAdd.ARM64
