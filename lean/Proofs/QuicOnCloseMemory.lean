import Proofs.QuicOnCloseChanged
import Expected.QuicOnCloseResult
namespace Quic.OnClose
open Quic.Baseline (Address)
open Quic.Put24.Contract (Profile)
variable {p : Profile} {c : Data p}

theorem Loans.untouchedRAM (h : Loans c) (yes : c.active)
    {x : Address} (mem : c.d.b.ram.Contains x) (miss : ¬ Listed c x) :
    ¬ Delta c x ∧ ¬ c.writable x := by
  have out : ¬ Delta c x := by
    rintro (stack|hit)
    · exact h.deepData.2 _ (h.closeIn.sub stack) mem
    · exact miss hit
  refine ⟨out,?_⟩
  rintro (frame|⟨_,hit⟩)
  · exact h.cleanRAM mem frame
  · exact out (listedFlag yes hit)

theorem untouchedResult {m n : ByteView} (no : ¬ c.active)
    (frame : ∀ x, c.d.b.ram.Contains x → n x = m x) :
    Result c m n := by
  refine ⟨?_,fun x mem _ => frame x mem⟩
  intro a v hit
  rw [unchanged no] at hit
  cases hit

end Quic.OnClose
