import Proofs.QuicStreamTellRISCV64ConnAdmit
import Proofs.QuicStreamTellRISCV64ConnNested
import Proofs.QuicStreamTellRISCV64Step
import Proofs.QuicStreamTellCalls

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid submem)
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {out : Address}
    {q : Request}

def ConnSeen (a : Invocation) (out : Address) (s t : RAMMachine) (es : ConnHandleLog) : Prop :=
  ∃ ctx, ConnHandleCall (a.calls (connSite .linuxRV)) ctx s es t ∧
    ConnHandle.RISCV64.registered.publicKey (a.calls (connSite .linuxRV)) ⟨ctx,s⟩ =
      connKey .linuxRV a.b a.calls out

theorem ConnSeen.pair {other : Invocation} {u v : RAMMachine} {xs ys : ConnHandleLog}
    (one : ConnSeen a out s t xs) (two : ConnSeen other out u v ys)
    (same : a.b = other.b) (links : a.calls = other.calls) : xs = ys := by
  obtain ⟨_,left,lkey⟩ := one
  obtain ⟨_,right,rkey⟩ := two
  exact connPaired (output := out) left right same links lkey rkey

structure ConnReturn (a : Invocation) (s t : RAMMachine) (out : Address)
    (q : Request) (es : ConnHandleLog) : Prop where
  bound : es.length ≤ 13
  status : t.regs.get? .x10 = some 0
  written : bytes a t = Quic.StreamFree.Registered.written (bytes a s)
    out q.connection
  pc : t.regs.get? .PC = some (continuation (a.calls (connSite .linuxRV)))
  keep : ∀ j : Register, j ≠ .PC → j ≠ .nextPC → j ≠ .x10 → j ≠ .x5 → j ≠ .x6 → j ≠ .x7 → j ≠ .x15 →
    t.regs.get? j = s.regs.get? j
  patch : t.mem = (Quic.HeapFree.RISCV64.patch s (a.physical out) 8
    q.connection).mem

theorem AtConn.execute (k : AtConn a s out) (e : Loaded l a) (z : ConnImage a)
    (data : HandleData a.b (bytes a s) q) (rest : Children RAMMachine) :
    ∃ es t, Route engine .linuxRV a.b (connChildren a rest) [.nested .connHandle (.inl es)] s t ∧
      ConnReturn a s t out q es ∧ ConnSeen a out s t es := by
  obtain ⟨ctx,p,map,entry,key⟩ := k.establishEntry e z data
  obtain ⟨log,t,run,_⟩ := connTotal entry
  have result := run.finish ConnHandle.RISCV64.linux_equal
  have store := result.output.1
  change t.mem = (patchWord s ctx.p.physical (ConnHandle.RISCV64.input ctx).word).mem at store
  rw [k.input e.geometry data p map,ConnHandle.Registered.Input.word] at store
  dsimp only at store
  rw [data.connValue,p] at store
  have raw : t.mem = (Quic.HeapFree.RISCV64.patch s (a.physical out) 8
      q.connection).mem := store
  have wr := store_bytes (s := s) e (v := out) (n := 8)
    (subvalid e.geometry.list k.dst) k.writable
    q.connection
  refine ⟨log,t,connNested e rest k.pc run key,⟨result.bound,result.status,?_,result.abi.1,
    result.abi.2,raw⟩,ctx,run,key⟩
  exact (bytes_mem_congr raw).trans wr

end Quic.StreamTell.RISCV64
