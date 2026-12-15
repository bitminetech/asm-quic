import Proofs.QuicStreamAdvanceX86Widths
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
set_option maxHeartbeats 2800000


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : Cpu}


open Quic.RangesRemove.X86_64 (data callTrace_data)
open Quic.RangesRemove.Registered (permitted)

theorem removeAllowed (e : Loaded l a) (srv : Services a d)
    (entry : admitted os d s)
    (arg : s.regs.rdi = listPtr (buffers a) (streamKey a))
    (request : s.regs.rsi = nestedOffset (buffers a))
    (stack : s.regs.rsp = frame (buffers a))
    (cap : (R.capacity s).toNat = 6)
    {t : Cpu} (tr : R.Traced d.actualEntry (R.callTrace d.actualEntry s) s t)
    {ev : Quic.RangesRemove.X86_64.Event} (member : ev ∈ R.callTrace d.actualEntry s) :
    eventAllowed os.profile (buffers a) (removeEvent d.actualEntry ev) := by
  let key : RangesRemove.Registered.Public :=
    ⟨d.actualEntry,s.regs.rdi,s.regs.rsi,s.regs.rsp,Remove.returnPC d,(R.count s).toNat,(R.index s).toNat,(R.capacity s).toNat⟩
  have allowed : permitted key true (data ev) := by
    obtain ⟨h,entry⟩ := entry
    cases os
    · exact callTrace_data .linux d s entry ev member
    · exact callTrace_data .windows d s entry ev member
    · exact callTrace_data .macos d s entry ev member
  obtain ⟨⟨i,pc,pos,limit⟩,nz⟩ := fetchAndWidth tr member
  have fetched : inside ((buffers a).removal os.profile) ev.pc (removeWidth d.actualEntry ev.pc) := by
    have spot : ev.pc = ((buffers a).removal os.profile).base + BitVec.ofNat 64 i := by
      change ev.pc = (buffers a).rangesPC os.profile + _
      rw [← (remove_pos e srv).2.1]
      exact pc
    have size : ((buffers a).removal os.profile).size = 73 := by cases os <;> rfl
    have within := inside_offset e.geometry.removeValid (d := i) (w := removeWidth d.actualEntry ev.pc)
      (by rw [size]; exact limit) pos
    exact spot.symm ▸ within
  refine permittedAccess e.geometry (tableFit a) arg cap ?_ ?_ fetched nz allowed
  · change inside ((buffers a).stackRead os.profile) (s.regs.rsi) 16
    rw [request]
    exact request_fit e
  · intro _
    change inside ((buffers a).stackRead os.profile) s.regs.rsp 8
    rw [stack]
    simpa using stack_inside e.geometry (off := 0) (width := 8) (by decide) (by decide)

end Quic.StreamAdvance.X86_64
