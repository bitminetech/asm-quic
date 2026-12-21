import Proofs.QuicConnTellLookup
import Expected.QuicConnTellX86LookupCall
import Proofs.QuicStreamAtX86

namespace Quic.ConnTell.X86_64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamAt.Registered (TraceEvent)
open X86

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem lookupEqual (os : OS) : Equal (StreamAt.X86_64.registered (lookupOS os)).Requirements := by
  cases os with
  | linux => exact StreamAt.X86_64.linux_equal
  | macos => exact StreamAt.X86_64.macos_equal
  | windows => exact StreamAt.X86_64.windows_equal

variable {os : OS} {l : Load os.profile} {s t u : Cpu}

theorem lookupUnique (first : lookupRaw l s t) (second : lookupRaw l s u) : t = u := by
  obtain ⟨es,len,ha⟩ := first
  obtain ⟨fs,len',hb⟩ := second
  have same : es.length = fs.length := len.trans len'.symm
  clear len len'
  induction ha generalizing fs u with
  | done => cases hb <;> simp_all
  | next _ instruction _ ih =>
    cases hb with
    | done => simp at same
    | next _ other remaining =>
      cases Option.some.inj (instruction.symm.trans other)
      exact ih _ remaining (Nat.succ.inj same)

theorem lookupTotal
    (start : (StreamAt.X86_64.registered (lookupOS os)).admitted (lookupLoad l) s) :
    ∃ es t, StreamAtCall l s es t ∧ lookupRaw l s t := by
  obtain ⟨es,t,run⟩ := StreamAtRun.total (lookupEqual os) start
  exact ⟨es,t,run,es,by cases os <;> exact run.ran⟩

end Quic.ConnTell.X86_64
