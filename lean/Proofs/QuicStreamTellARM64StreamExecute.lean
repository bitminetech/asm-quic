import Proofs.QuicStreamTellARM64StreamSaved

namespace Quic.StreamTell.ARM64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.Handle.Registered (TraceEvent)
open Arm64

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {a : Invocation os} {l inner : Load os.profile} {s t u : Arm64.State}
  {i : Fin 5} {out : Quic.Baseline.Address} {es : StreamLog}

open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (written)
variable {m : Bytes} {slots : List (Nat × Quic.Baseline.Address)} {q : Request}

structure StreamReturn (a : Invocation os) (s t : Arm64.State) (i : Fin 5) : Prop where
  status : StreamHandle.ARM64.argument t 0 = 0
  frame : Framed a t
  pc : t.pc = (continuation (a.calls (streamSite os.profile i)))
  sp : t.sp = s.sp
  keep : ∀ j : BitVec 5, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 3 → j ≠ 4 → j ≠ 5 → j ≠ 6 → j ≠ 7 → j ≠ 8 → j ≠ 9 →
    t.regs.read j = s.regs.read j
  live : t.status = .Running
  ambient : Handle.ARM64.ambient t = Handle.ARM64.ambient s

theorem AtStream.execute (k : AtStream a i s out) (e : Loaded l a) (z : StreamImage a inner)
    (data : HandleData a.b (bytes s.mem) q) (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (rest : Children Arm64.State) :
    ∃ es t, Route engine os.profile a.b (streamChildren a inner rest) [.nested .streamHandle (.inl es)] s t ∧
      StreamReturn a s t i ∧ Installed os.profile a.b (written m out q.stream) (bytes t.mem) slots ∧
      es.length ≤ 31 ∧ StreamRun a inner i out s t es := by
  obtain ⟨log,t,run⟩ := k.run e z data
  obtain ⟨⟨_,live,status,pc,sp,mem,keep,ambient,_⟩,len⟩ := run.finish
  rw [k.value e.geometry data,k.output] at mem
  have after := (k.saved e.geometry bank).publish e.geometry k.dst q.stream
  rw [← mem] at after
  refine ⟨log,t,run.nested e rest (congrArg some k.pc),
    ⟨status,after.frame,pc.trans (handleTarget _).symm,sp,keep,live,ambient⟩,after.bank,by omega,run⟩

end Quic.StreamTell.ARM64
