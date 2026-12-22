import Proofs.QuicFinishedMacARM64Reload
import Proofs.QuicFinishedMacARM64Direct

namespace Quic.FinishedMac.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta Header inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


variable {delta : Address}

open Quic.HkdfExtract.ARM64 (Area AccessOK)
open Crypto.HMACSHA256.ARM64 (EntryCode localBodies programAt routineAddress)

abbrev macLow (s : State) := spot s 592

theorem Entry.sub (e : Entry os base s) (hit : within (macLow s) 1200 a) : within (bottom s) 1792 a :=
  e.stack.sub (i:=592) (j:=1200) (by decide) (by decide) _ hit

theorem Stable.images (h : Stable s m) (e : Entry os base s) (g : Supply os base delta s) :
    Images os (expandPC base) s m :=
  g.loaded m h.keep.perm (fun _ => h.clearRead e)

theorem Stable.area (h : Stable s m) (e : Entry os base s) (g : Supply os base delta s) :
    Area (hmacPC (win os) base) (macLow s) (reg s 1) := by
  have img := h.images e g
  refine ⟨⟨e.stack.segment (by decide) (by decide),e.stack.mod16 (by decide)⟩,
    e.buffers.dst.bound,g.outputAligned,?_,img.shaExtent,?_⟩
  · exact fun p hit d => e.buffers.dst.apart p d (e.sub hit)
  · intro p hit
    have sep := img.shaFree p hit
    exact ⟨fun w => e.off.mp sep.1 (e.sub w),sep.2.2⟩

theorem Entry.index (e : Entry os base s) (hit : within (macLow s) 1088 a) :
    ∃ i, i+1 ≤ 1792 ∧ a = spot s i := by
  have h := e.sub (a:=a) ⟨hit.1,by have := hit.2;omega⟩
  unfold within at h
  refine ⟨a.toNat-(bottom s).toNat,by omega,?_⟩
  rw [← BitVec.toNat_inj]
  unfold spot
  rw [e.stack.index (by omega)]
  omega

theorem Stable.access (h : Stable s m) (e : Entry os base s) (g : Supply os base delta s) :
    AccessOK (macLow s) (reg s 1) m := by
  constructor
  · intro a ha
    obtain ⟨i,fit,rfl⟩ := e.index ha
    exact h.read e fit
  · intro a ha
    obtain ⟨i,fit,rfl⟩ := e.index ha
    exact h.permit e fit
  · intro a ha
    rw [writable h.keep]
    exact g.outputWrite a ha

theorem Stable.bodies (h : Stable s t.mem) (e : Entry os base s) (g : Supply os base delta s) :
    EntryCode (hmacPC (win os) base) t := by
  have img := h.images e g
  exact ⟨(img.crypto _ (List.mem_cons_self ..)).2.1,
    (img.crypto _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.1,
    (img.crypto _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).2.1,
    img.shaLoaded⟩

open Quic.ExpandLabel (collect collect_size)
open Quic.HkdfExtract (input Filled encoded block)

theorem encode (e : Entry os base s) (hi : k+24 < 1792)
    (h : Header m.read64 (spot s k)) :
    Crypto.HMACSHA256.EncodedByteList m (spot s k)
      (block (some (collect m.read8 (spot s (k+24)) 32))) := by
  have ne : spot s (k+24) ≠ 0 := by
    intro bad
    have nat := e.stack.index hi
    rw [show atByte (bottom s) (k+24) = 0 from bad] at nat
    simp at nat
  have eq : input m.read8 (spot s (k+24)) = some (collect m.read8 (spot s (k+24)) 32) := if_neg ne
  rw [← eq]
  apply encoded h
  unfold spot
  rw [plus]
  exact Filled.copy ne (fun _ _ => rfl)

end Quic.FinishedMac.ARM64
