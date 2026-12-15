import Expected.QuicV2ARM64Baseline

namespace Quic.V2.ARM64
open Arm64 hiding TraceEvent
open Quic.Vget (TraceEvent Apart relativeAddress wireBytes width)
open Quic.Vget.ARM64 (OS Fetched Entry expectedTrace)
open Registered (Public)

set_option maxHeartbeats 2800000
set_option maxRecDepth 6400
set_option linter.unusedSimpArgs false

open Quic.SetLossTimer.RFC9002 (Prefix)

def Clear (r : Word) (es : List TraceEvent) := ∀ e ∈ es, e.1 ≠ r
abbrev Until (r : Word) := Prefix advance (fun t => t.pc = r)
variable {b r : Word} {s t : State} {es : List TraceEvent}

private theorem fetchPlain (p : Word) (ws : List (BitVec 32)) (s : State) :
    (Program.ofWords p ws [] noSyscalls).fetchMem s.mem s.pc =
      (Program.ofWords 0 [] [] noSyscalls).fetchMem s.mem s.pc := by
  simp [Program.ofWords,Program.fetchMem,Program.externAt?,Program.hookAtOff?]

private theorem scalarUntil {ws : List (BitVec 32)}
    (h : Fetched (Program.ofWords b ws [] noSyscalls) s es t) (no : Clear r es) : Until r s t := by
  induction h with
  | done => exact .done _
  | next live fetch _ ih =>
    refine .next (no _ List.mem_cons_self) ?_ (ih (fun _ h => no _ (List.mem_cons_of_mem _ h)))
    rw [fetchPlain] at fetch
    unfold advance
    rw [fetch]
    rfl

private theorem bodyUntil (h : FetchedReturn (program b) s es t) (no : Clear r es) :
    Until r s t := by
  induction h with
  | done => exact .done _
  | @next s t u i es live fetch step _ ih =>
    have head := no _ List.mem_cons_self
    have obs : (observeReturn s i).1 = s.pc := by unfold observeReturn; split <;> rfl
    rw [obs] at head
    refine .next head ?_ (ih (fun _ h => no _ (List.mem_cons_of_mem _ h)))
    unfold program at fetch
    rw [fetchPlain] at fetch
    unfold advance
    rw [fetch,← step]
    rfl

theorem Route.untilReturn {ls} (h : Route b s es ls t) (no : Clear r es) : Until r s t := by
  induction h with
  | body h => exact bodyUntil h no
  | scalar h => exact scalarUntil h no
  | invoke _ h _ => exact scalarUntil h no
  | append _ _ ih jh =>
    exact (ih (fun _ h => no _ (List.mem_append_left _ h))).trans
      (jh (fun _ h => no _ (List.mem_append_right _ h)))

theorem Call.leaf {os : OS} (a : Call os) : a.key.leaf = a.l.actualEntry - 57008 := by
  change (Linked.sites os.profile).leaf + a.l.slide = _
  rw [a.l.entryIdentity,a.linked.1.entry,BitVec.add_comm _ a.l.slide,BitVec.add_comm _ a.l.slide,
    BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have point (o : OS) : (Linked.sites o.profile).leaf =
      (Linked.sites o.profile).entry + (-57008) := by cases o <;> decide +kernel
  exact congrArg (a.l.slide + ·) (point os)

end Quic.V2.ARM64
