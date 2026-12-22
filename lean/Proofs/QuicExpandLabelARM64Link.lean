import Proofs.QuicExpandLabelARM64Pack

namespace Quic.ExpandLabel.ARM64
open Quic.HkdfExtract
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src dst : Address} {l : Memory}

variable {pc : Nat} {start : State}

open Crypto.HMACSHA256.ARM64 (routineAddress programAt localBodies shaAddress entry finish key)
open Crypto.HKDFSHA256.ARM64 (expand expandCode)
open Crypto.ARM64.Imported (codeLoaded_of_cells program_code_length InstructionObservation)

theorem Entry.index (e : Entry os base s) (hit : within (bottom s) 1296 a) :
    ∃ i, i+1 ≤ 1408 ∧ a = spot s i := by
  unfold within at hit
  refine ⟨a.toNat-(bottom s).toNat,by omega,?_⟩
  rw [← BitVec.toNat_inj]
  unfold spot
  rw [e.stack.index (by omega)]
  omega


theorem Local.loaded (e : Entry os base s) (h : Local s m)
    (r : Crypto.HMACSHA256.Routine) (mem : r ∈ localBodies) :
    (programAt r (routineAddress (hmacPC (win os) base) r)).CodeLoaded m := by
  obtain ⟨_,loaded,sep⟩ := e.crypto r mem
  apply codeLoaded_of_cells loaded
  intro i hi
  simp only [programAt,List.length_map,Array.length_toList] at hi
  exact h.unchanged _ (sep i hi).1


theorem Entry.codeFreeAt (e : Entry os base s) :
    ∀ p, expandCode (hmacPC (win os) base) p → ¬ within (bottom s) 1408 p := by
  let b := hmacPC (win os) base
  have routine (r : Crypto.HMACSHA256.Routine) (hr : r ∈ localBodies)
      (p : Address) (hit : within (routineAddress b r) r.image.size p) :
      ¬ within (bottom s) 1408 p := by
    obtain ⟨bound,_,clear⟩ := e.crypto r hr
    let i := p.toNat - (routineAddress b r).toNat
    unfold within at hit
    have hi : i < r.image.size := by unfold i;omega
    have eq : p = offset (routineAddress b r) i := by
      rw [← BitVec.toNat_inj,offsetNat _ _ (by omega)]
      unfold i;omega
    rw [eq];exact e.off.mp (clear i hi).1
  rintro p ((hash|⟨r,hr,hit⟩)|hit)
  · exact e.off.mp (e.shaFree p hash).1
  · exact routine r (by rcases hr with rfl|rfl|rfl <;> simp [localBodies]) _ hit
  · exact routine expand (by simp [localBodies]) _ hit

structure Linked (os : OS) (base : Address) (s t : State) : Prop where
  fixed : Local s t.mem
  prep : Prepared (hmacPC (win os) base) (bottom s) t (parameters s)
  link : t.readReg64 .lr = base+436
  length : reg t 24 = reg s 5
  dst : reg t 25 = reg s 6

theorem prepared (e : Entry os base s) (fixed : Local s t.mem)
    (live : t.status = .Running) (pc : t.pc = routineAddress (hmacPC (win os) base) expand)
    (sp : t.sp = work s) (keyArg : reg t 0 = spot s 832) (msgArg : reg t 1 = spot s 888)
    (lenArg : reg t 2 = spot s 992) (workArg : reg t 3 = spot s 1000) (outArg : reg t 4 = spot s 1208)
    (data : Staged (bottom s) 832 t.mem (parameters s)) :
    Prepared (hmacPC (win os) base) (bottom s) t (parameters s) := by
  refine ⟨e.stack,data,sp.trans (workSpot s),keyArg,msgArg,lenArg,workArg,outArg,pc,live,
    fixed.loaded e expand (by simp [localBodies]),
    fixed.loaded e Crypto.HMACSHA256.ARM64.key (by simp [localBodies]),
    fixed.loaded e finish (by simp [localBodies]),?_,e.shaExtent,e.codeFreeAt,?_,?_⟩
  · apply codeLoaded_of_cells e.shaLoaded
    intro i hi
    rw [program_code_length] at hi
    exact fixed.unchanged _ (e.shaFree _ (inside e.shaExtent hi)).1
  · intro a ha
    obtain ⟨i,fit,rfl⟩ := e.index ha
    exact fixed.read e fit
  · intro a ha
    obtain ⟨i,fit,rfl⟩ := e.index ha
    exact fixed.permit e fit

end Quic.ExpandLabel.ARM64
