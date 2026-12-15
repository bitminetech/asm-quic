import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86LinkRead
import Expected.QuicStreamAdvanceX86Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveX86Baseline


namespace Quic.StreamAdvance.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : Cpu}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
open Quic.HeapFree.X86_64 (ambient preserved)
variable {p : Buffers} {t : Cpu} {m : Bytes} {i : Nat}

def lastTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨addr p.entry 144,3,[]⟩,
   ⟨addr p.entry 147,2,[]⟩]

theorem lastTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ lastTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [lastTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · apply siteBound g 144 3 (by decide) (by decide)
    simp
  · apply siteBound g 147 2 (by decide) (by decide)
    simp

theorem testLast (e : Loaded l a) (ctl : Control a s) (pc : Located a s 144)
    {off : Nat} (h : Held a s off) {v : Address}
    (word : s.regs.rax = v) :
    ∃ t, Segment a d (lastTrace (buffers a) (streamKey a)) s t ∧
      Located a t (if v = 0 then 149 else 153) ∧ Control a t ∧
      bytes t.mem = bytes s.mem ∧ Held a t off ∧ t.regs.rax = v := by
  let p := buffers a
  have safe := lastTraceSafe e.geometry (tableFit a)
  let u := scalar p.entry s 144
  let t := scalar p.entry u 147
  have path : Steps p.entry p.heapEntry (lastTrace p (streamKey a)) s t :=
    simpleStep e ctl pc (by decide) (by decide)
      (scalarStep (s := u) 147 (by decide) (ctl.image e) rfl ctl.live (canonical_code e)
        (by intro h;contradiction) (by intro h;contradiction) (.stop t))
  have flag : u.flags.zf = decide (v = 0) := by
    change (Quic.HeapFree.X86_64.logic s .q s.regs.rax).flags.zf = _
    rw [Quic.HeapFree.X86_64.flag_zero,word]
  refine ⟨t,Segment.straight path safe,?_,ctl.keep rfl rfl (fun _ _ => rfl) rfl rfl,
    rfl,⟨h.base,h.offset,h.state⟩,word⟩
  change addr p.entry (if !u.flags.zf then 153 else 149) =
    addr p.entry (if v = 0 then 149 else 153)
  rw [flag];by_cases z : v = 0 <;> simp [z]

end Quic.StreamAdvance.X86_64
