import Expected.QuicStateSizeARM64
import Proofs.QuicStateSizeContract
import Proofs.QuicLayoutARM64Replay
import Proofs.QuicStreamDropRxARM64Memory
import Proofs.QuicShellInitARM64

namespace Quic.StateSize.ARM64

open Arm64 hiding TraceEvent
open Quic.Baseline (Address Region Equal)
open Quic.Put24.Contract (Load Profile Event)
open Quic.Layout.ARM64 (OS configPtr extentPtr outputPtr byteAt)
open Quic.Layout.Registered (Observation)
open Quic.StateSize.Registered
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.CloseTimer.ARM64 (word_roundtrip write64_readOutside write64_canRead)
open Quic.ShellInit.ARM64 (saveBase saved slot saveWords savePre save readPair readLast alignedMask saveAligned atSite)
open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)

def scratch (s : State) : Region := ⟨work s,144⟩
def resultRegion (s : State) : Region := ⟨extentPtr s,8⟩

structure Start (os : OS) (base : Address) (s : State) : Prop where
  image : hasImage os base s.mem
  running : s.status = .Running
  pc : s.pc = base
  stack : s.sp.toNat % 16 = 0
  room : 144 ≤ s.sp.toNat
  code : (Region.mk base 108).Valid
  stackApart : (scratch s).Disjoint ⟨base,108⟩
  resultApart : (resultRegion s).Disjoint ⟨base,108⟩
  stackWrite : ∀ i n, i+n ≤ 96 → s.mem.canWrite (saveBase s + BitVec.ofNat 64 i) n = true
  workWrite : ∀ i n, i+n ≤ 144 → s.mem.canWrite (work s + BitVec.ofNat 64 i) n = true
  stackRead : ∀ i n, i+n ≤ 144 → s.mem.canRead (work s + BitVec.ofNat 64 i) n = true
  outWrite : s.mem.canWrite (extentPtr s) 8 = true

theorem save_eq (s : State) : saveBase s = work s + 48 := by unfold work saveBase; bv_omega

theorem Entry.start {os l a} (e : Entry os l a) : Start os l.actualEntry a.cpu := by
  have g := e.geometry
  refine ⟨e.image,e.running,e.pc,?_,?_,?_,?_,?_,?_,e.writeStack,e.readStack,e.writeResult⟩
  · cases os <;> exact g.align.2.2
  · cases os <;> exact g.stackRoom
  · cases os <;> exact g.codeValid
  · have h := g.stackApart ((buffers l a).code os.profile) (by simp)
    cases os <;> exact h
  · have h := g.resultApart ((buffers l a).code os.profile) (by simp)
    cases os <;> exact h
  · intro i n fit
    rw [save_eq, BitVec.add_assoc, show (48 : Address) = BitVec.ofNat 64 48 from rfl,
      ← BitVec.ofNat_add]
    exact e.writeStack _ _ (by omega)

theorem inside {r : Region} (valid : r.Valid) {d : Nat} (fit : d < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 d) := by
  have eq := offset_nat valid (d := d) (w := 1) fit (by decide)
  unfold Region.Contains
  omega

theorem Start.valid {os b s} (e : Start os b s) : (scratch s).Valid := by
  change (s.sp-144).toNat+144 ≤ 2^64
  rw [BitVec.toNat_sub_of_le (show (144 : Address).toNat ≤ s.sp.toNat from e.room)]
  have h := e.room
  change s.sp.toNat-144+144 ≤ 2^64
  omega

theorem Start.inScratch {os b s} (e : Start os b s) {d : Nat}
    (fit : d + 8 ≤ 144) (i : Nat) (hi : i < 8) :
    (scratch s).Contains (work s + BitVec.ofNat 64 d + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact inside e.valid (by change d + i < 144; omega)

theorem Start.inSave {os b s} (e : Start os b s) (k : Nat) (hk : k < 12)
    (i : Nat) (hi : i < 8) : (scratch s).Contains (slot s k + BitVec.ofNat 64 i) := by
  rw [slot,save_eq,BitVec.add_assoc (work s) 48,show (48 : Address) = BitVec.ofNat 64 48 from rfl,
    ← BitVec.ofNat_add]
  exact e.inScratch (by omega) i hi

structure Storage (s : State) (m : Memory) (k : Nat) : Prop where
  safe : MemoryFrame (scratch s).Contains s.mem m
  restore : ∀ i, i < k → m.read64 (slot s i) = saved s i

theorem initialStorage (s : State) : Storage s s.mem 0 :=
  ⟨.refl _ _,fun i hi => by omega⟩

theorem Storage.push {os base s k m} (e : Start os base s)
    (f : Storage s m k) (hk : k < 12) :
    Storage s (m.write64 (slot s k) (saved s k)) (k+1) := by
  refine ⟨f.safe.trans (.word _ _ _ (e.inSave k hk)),?_⟩
  · intro i hi
    by_cases same : i = k
    · subst i; exact word_roundtrip _ _ _
    rw [write64_readOutside, f.restore i (by omega)]
    intro j hj l hl eq
    unfold slot at eq
    rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add] at eq
    have v := congrArg (fun p : Address => (p - saveBase s).toNat) eq
    simp only [BitVec.add_comm (saveBase s), BitVec.add_sub_cancel,BitVec.toNat_ofNat] at v
    omega


theorem Fetched.append {p : Program} {s t u : State} {a b : List TraceEvent}
    (left : Fetched p s a t) (right : Fetched p t b u) : Fetched p s (a ++ b) u := by
  induction left with
  | done => exact right
  | next run fetch _ ih => exact .next run fetch (ih right)


theorem frameFetch {os base s m} (e : Start os base s)
    (f : MemoryFrame (scratch s).Contains s.mem m) (i : Fin (words os).length) :
    (program os base).fetchMem m (atSite base i) = decode (words os)[i.val] := by
  obtain ⟨aligned, executable, word⟩ := e.image i
  change (atSite base i).toNat % 4 = 0 at aligned
  change s.mem.canExec (atSite base i) 4 = true at executable
  change s.mem.read32 (atSite base i) = _ at word
  have exec := (f.executable (atSite base i) 4).trans executable
  have word' : m.read32 (atSite base i) = (words os)[i.val] := by
    rw [← word, f.read32]
    intro j hj h
    apply e.stackApart _ h
    rw [atSite,BitVec.add_assoc,← BitVec.ofNat_add]
    exact inside e.code (by change 4*i.val+j < 108; have hh : i.val < 27 := i.isLt; omega)
  have noHook : (program os base).externAt? (atSite base i) = none := rfl
  simp [Program.fetchMem, noHook, aligned, exec, word']

theorem retired {os base s t u i event stepIndex}
    (e : Start os base s) (f : MemoryFrame (scratch s).Contains s.mem t.mem)
    (run : t.status = .Running) (pc : t.pc = atSite base stepIndex)
    (bound : stepIndex < (words os).length)
    (decoded : decode (words os)[stepIndex] = some i)
    (seen : observe t i = event) (eval : (program os base).evalInst i t = u) :
    Fetched (program os base) t [event] u := by
  have fetch : (program os base).fetchMem t.mem t.pc = some i := by
    rw [pc]
    exact (frameFetch e f ⟨stepIndex, bound⟩).trans decoded
  rw [← seen]
  have tail : Fetched (program os base) ((program os base).evalInst i t) [] u :=
    eval.symm ▸ .done u
  exact .next run fetch tail


end Quic.StateSize.ARM64
