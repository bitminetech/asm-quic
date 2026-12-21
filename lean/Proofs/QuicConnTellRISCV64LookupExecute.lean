import Proofs.QuicConnTellRISCV64LookupAdmit
import Proofs.QuicConnTellRISCV64LookupNested
import Proofs.QuicConnTellRISCV64Step
import Proofs.QuicConnTellCalls

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid submem)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine}
    {idx : Nat}

def LookupSeen (a : Invocation) (s t : RAMMachine) (es : StreamAtLog) : Prop :=
  ∃ ctx, StreamAtCall (a.calls (lookupSite .linuxRV)) ctx s es t ∧
    StreamAt.RISCV64.registered.publicKey (a.calls (lookupSite .linuxRV)) ⟨ctx,s⟩ =
      lookupKey .linuxRV a.b a.calls

theorem LookupSeen.pair {other : Invocation} {u v : RAMMachine} {xs ys : StreamAtLog}
    (one : LookupSeen a s t xs) (two : LookupSeen other u v ys)
    (same : a.b = other.b) (links : a.calls = other.calls) : xs = ys := by
  obtain ⟨_,left,lkey⟩ := one
  obtain ⟨_,right,rkey⟩ := two
  exact lookupPaired left right same links lkey rkey

structure LookupReturn (a : Invocation) (s t : RAMMachine)
    (idx : Nat) (es : StreamAtLog) : Prop where
  bound : es.length ≤ 8
  status : t.regs.get? .x10 = some 0
  written : bytes a t = Quic.StreamFree.Registered.written (bytes a s)
    (scratchAt .linuxRV a.b 24) (StreamFree.word (a.b.layout.slot idx))
  pc : t.regs.get? .PC = some (continuation (a.calls (lookupSite .linuxRV)))
  keep : ∀ j : Register, j ≠ .PC → j ≠ .nextPC → j ≠ .x10 → j ≠ .x13 → j ≠ .x14 → j ≠ .x15 →
    t.regs.get? j = s.regs.get? j
  patch : t.mem = (Quic.HeapFree.RISCV64.patch s (a.physical (scratchAt .linuxRV a.b 24)) 8
    (StreamFree.word (a.b.layout.slot idx))).mem

theorem AtLookup.execute (k : AtLookup a s) (e : Loaded l a) (z : LookupImage a)
    (data : LookupData .linuxRV a.b (bytes a s) idx) (rest : Children RAMMachine) :
    ∃ es t, Route engine .linuxRV a.b (lookupChildren a rest) [.nested .streamAt (.inl es)] s t ∧
      LookupReturn a s t idx es ∧ LookupSeen a s t es := by
  obtain ⟨ctx,p,map,entry,key⟩ := k.establishEntry e z data
  obtain ⟨log,t,run,_⟩ := lookupTotal entry
  have result := run.finish StreamAt.RISCV64.linux_equal
  have store := result.output.1
  change t.mem = (patchWord s ctx.p.physical (StreamAt.Registered.Input.mk (mappedBytes ctx.mapping ctx.p.tablePtr 8) (mappedBytes ctx.mapping ctx.p.indexPtr 8)).word).mem at store
  rw [k.input e.geometry data p map,StreamAt.Registered.Input.word] at store
  dsimp only at store
  rw [data.result,p] at store
  have raw : t.mem = (Quic.HeapFree.RISCV64.patch s (a.physical (scratchAt .linuxRV a.b 24)) 8
      (StreamFree.word (a.b.layout.slot idx))).mem := store
  have wr := store_bytes (s := s) e (v := (scratchAt .linuxRV a.b 24)) (n := 8)
    (subvalid e.geometry.scratch (e.geometry.frameWord (outputFit _) (by decide))) (k.writable e.geometry)
    (StreamFree.word (a.b.layout.slot idx))
  refine ⟨log,t,lookupNested e rest k.pc run key,⟨result.bound,result.status,?_,result.abi.1,
    result.abi.2,raw⟩,ctx,run,key⟩
  exact (bytes_mem_congr raw).trans wr

end Quic.ConnTell.RISCV64
