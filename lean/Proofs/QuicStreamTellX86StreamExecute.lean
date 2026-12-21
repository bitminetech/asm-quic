import Proofs.QuicStreamTellX86StreamSaved

namespace Quic.StreamTell.X86_64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.Handle.Registered (TraceEvent)
open X86

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {a : Invocation os} {l inner : Load os.profile} {s t u : Cpu}
  {i : Fin 5} {out : Quic.Baseline.Address} {es : StreamLog}

open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (written)
variable {m : Bytes} {slots : List (Nat × Quic.Baseline.Address)} {q : Request}

structure StreamReturn (a : Invocation os) (s t : Cpu) (i : Fin 5) : Prop where
  status : t.regs.rax = 0
  frame : Framed a t
  pc : t.rip = (continuation (a.calls (streamSite os.profile i)))
  sp : t.regs.rsp = a.b.fp os.profile
  keep : Handle.X86_64.nonvolatile t = Handle.X86_64.nonvolatile s
  live : t.ms = none
  ambient : Handle.X86_64.ambient t = Handle.X86_64.ambient s

theorem AtStream.execute (k : AtStream a i s out) (e : Loaded l a) (z : StreamImage a inner)
    (data : HandleData a.b (bytes s.mem) q) (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (rest : Children Cpu) :
    ∃ es t, Route engine os.profile a.b (streamChildren a inner rest) [.nested .streamHandle (.inl es)] s t ∧
      StreamReturn a s t i ∧ Installed os.profile a.b (written m out q.stream) (bytes t.mem) slots ∧
      es.length ≤ 31 ∧ StreamRun a inner i out s t es := by
  obtain ⟨log,t,run⟩ := k.run e z data
  obtain ⟨⟨_,live,status,pc,sp,mem,keep,ambient,_⟩,len⟩ := run.finish
  rw [k.value e.geometry data,k.output] at mem
  have after := (k.saved e.geometry bank (handleLoad (a.calls (streamSite os.profile i))).actualEntry).publish e.geometry k.dst q.stream
  rw [← mem] at after
  refine ⟨log,t,run.nested e rest (congrArg some k.pc),
    ⟨status,after.frame,pc.trans (handleTarget _).symm,?_,keep,live,ambient⟩,after.bank,by omega,run⟩
  rw [sp,k.sp,childSP,xstack]
  exact BitVec.sub_add_cancel _ _

end Quic.StreamTell.X86_64
