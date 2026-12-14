import Expected.QuicSlotARM64Baseline
import Proofs.QuicSlotBaseline
import Proofs.QuicSlotARM64Integration

noncomputable section
namespace Quic.Slot.ARM64

open Arm64
open Quic.Baseline
open Quic.Put24.Contract (Profile Load Fits)
open Quic.Slot.Registered

set_option maxHeartbeats 800000
set_option maxRecDepth 8000

private theorem samePath {s r : State} (h : Agrees (values s) (values r)) :
    executionPath s = executionPath r := by
  have ran : InRange s ↔ InRange r := h.valid
  unfold executionPath
  by_cases ok : InRange s
  · rw [if_pos ok,if_pos (ran.mp ok)]
    have gen : Current s ↔ Current r := h.current ok
    by_cases hit : Current s
    · have flag : Vacant s ↔ Vacant r := h.empty ok hit
      rw [if_pos hit,if_pos (gen.mp hit)]
      simp only [flag]
    · rw [if_neg hit,if_neg (mt gen.mpr hit)]
  · rw [if_neg ok,if_neg (mt ran.mpr ok)]

private theorem sameTrace (base : Word) {s r : State} (p : ptrs s = ptrs r)
    (h : Agrees (values s) (values r)) : expectedTrace base s = expectedTrace base r := by
  unfold expectedTrace
  rw [samePath h]
  apply List.map_congr_left
  intro i _
  have off : candidateAddr s = candidateAddr r :=
    by
      change (ptrs s).state + (values s).offset = (ptrs r).state + (values r).offset
      rw [p,h.offset]
  simp only [ptrs,Pointers.mk.injEq] at p
  obtain ⟨_,a,b,c,d,e,f⟩ := p
  simp only [expectedObservation,off,a,b,c,d,e]

private theorem bounded (os : OS) (s : State) : Bounded os.profile ((executionPath s).map (fun i => 4 * i)) := by
  unfold Bounded executionPath
  cases os <;> split <;> repeat' first | split | decide +kernel

private theorem bounds (os : OS) (base : Word) (s : State) :
    FetchBounds os.profile base (expectedTrace base s) := by
  refine ⟨((executionPath s).map (fun i => 4 * i)),bounded os s,?_⟩
  simp only [expectedTrace,List.map_map]
  rfl

theorem equal (os : OS) : Equal (Registered.requirements (registered os)) := by
  apply baseline
  · intro l k n s e
    obtain ⟨t,run⟩ := (complete l.actualEntry s e.1.entry).1
    exact ⟨_,t,run⟩
  · intro l k n s a t e run
    obtain ⟨eq,ret⟩ := (complete l.actualEntry s e.1.entry).2 a t run
    refine ⟨congrArg some ret.2.1,ret,byte_effects _ _ _ _ e.1.entry run,?_,
      data_regions _ _ k n _ _ e.1.entry e.2.state run⟩
    rw [eq]
    exact bounds os l.actualEntry s
  · intro l k n s a t r b u es er p h x y
    exact ((complete _ _ es.1.entry).2 a t x).1.trans
      ((sameTrace l.actualEntry p h).trans ((complete _ _ er.1.entry).2 b u y).1.symm)
  · exact caller_continuation

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

end Quic.Slot.ARM64
