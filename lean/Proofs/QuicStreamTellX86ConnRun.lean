import Proofs.QuicStreamTellConn
import Expected.QuicStreamTellX86ConnCall
import Proofs.QuicConnHandleX86

namespace Quic.StreamTell.X86_64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.ConnHandle.Registered (TraceEvent)
open X86

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem connEqual (os : OS) : Equal (ConnHandle.X86_64.registered (connOS os)).Requirements := by
  cases os with
  | linux => exact ConnHandle.X86_64.linux_equal
  | macos => exact ConnHandle.X86_64.macos_equal
  | windows => exact ConnHandle.X86_64.windows_equal

variable {os : OS} {l : Load os.profile} {s t u : Cpu}

theorem connUnique (first : connRaw l s t) (second : connRaw l s u) : t = u := by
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

theorem connTotal
    (start : (ConnHandle.X86_64.registered (connOS os)).admitted (connLoad l) s) :
    ∃ es t, ConnHandleCall l s es t ∧ connRaw l s t := by
  obtain ⟨es,t,run⟩ := ConnHandleRun.total (connEqual os) start
  exact ⟨es,t,run,es,by cases os <;> exact run.ran⟩

end Quic.StreamTell.X86_64
