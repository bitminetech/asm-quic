import Proofs.QuicTPWriteARM64CopyScope

namespace Quic.TPWrite.ARM64

open Arm64
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 8} {ptr : Address} {xs : List UInt8}

variable {off : Nat}

def copyLog (b : Buffers) (k : Fin 8) (ptr : Address) (off n : Nat) :=
  [⟨b.entry + BitVec.ofNat 64 (moveBase k),4,[]⟩] ++
    walkLog ptr b k off 0 n

theorem copyLength (b : Buffers) (k : Fin 8) (ptr : Address) (off n : Nat) :
    (copyLog b k ptr off n).length = 1 + 4 * n := by
  simp only [copyLog,List.length_append,List.length_cons,List.length_nil,walkLength]

theorem copyScope (e : Loaded l a) (k : Fin 8) (wire : FromBytes os.profile a.b (bytes s.mem) ptr xs)
    (fit : off + xs.length ≤ 88) :
    Scoped os.profile a.b (copyLog a.b k ptr off xs.length) := by
  have tail := walkScope e k wire (i := 0) (n := xs.length) (by omega) fit
  have bound := moveBound k
  exact Scoped.cons (e.geometry.observed (by rw [size];omega) (by decide) noAccess) tail

theorem copyBytes (e : Loaded l a) (wire : FromBytes os.profile a.b (bytes s.mem) ptr xs)
    (fit : off + xs.length ≤ 88) (pc : At a s (moveBase k)) (dst : reg s 0 = dest a.b off)
    (src : reg s 1 = ptr) (count : reg s 2 = BitVec.ofNat 64 xs.length)
    (sp : s.sp = a.b.fp os.profile) :
    ∃ t, Runs a (copyLog a.b k ptr off xs.length) s t ∧ Copied a k ptr xs off s t := by
  have r := moveAt0 (k := k) e pc
  have small : (reg s 2 == 0#64) = true ↔ 0 = xs.length := by
    rw [beq_iff_eq,count,← BitVec.toNat_inj,BitVec.toNat_ofNat]
    change _ % _ = 0 ↔ _
    omega
  have h : Moving a k ptr xs off s (opb40000a2 s) 0 := by
    unfold opb40000a2
    simp only [small]
    split
    · refine ⟨⟨?_,pc.live,pc.frame⟩,Copying.start wire fit,dst,by simpa [source] using src,
        count,sp,rfl,fun _ _ _ => rfl⟩
      rw [if_pos (by assumption),BitVec.ofNat_add]
      change s.pc + 20 = _
      rw [pc.pc,BitVec.add_assoc]
      rfl
    · refine ⟨⟨?_,pc.live,pc.frame⟩,Copying.start wire fit,dst,by simpa [source] using src,
        count,sp,rfl,fun _ _ _ => rfl⟩
      rw [if_neg (by assumption),BitVec.ofNat_add]
      change s.pc + 4 = _
      rw [pc.pc,BitVec.add_assoc]
      rfl
  obtain ⟨u,run,d⟩ := walk e xs.length h (by omega)
  exact ⟨u,r.append run,d⟩

end Quic.TPWrite.ARM64
