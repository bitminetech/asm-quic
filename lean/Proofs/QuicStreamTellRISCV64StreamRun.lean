import Expected.QuicStreamTellRISCV64StreamCall
import Proofs.QuicStreamHandleRVCall
import Proofs.QuicStreamTellHandleWindow

noncomputable section
namespace Quic.StreamTell.RISCV64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.Handle.Registered (TraceEvent)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {a : Invocation} {l inner : Load .linuxRV} {s t u : RAMMachine}
  {i : Fin 5} {out : Quic.Baseline.Address} {es : StreamLog}

theorem streamEntry (e : Loaded l a) (j : Fin 5) :
    (a.calls (streamSite .linuxRV j)).actualEntry = a.b.child .streamHandle := by
  have h := e.located.child (streamSite .linuxRV j)
  rw [(streamWindow _ _).1] at h
  exact h.symm

theorem streamUnique (one : streamRaw s t) (two : streamRaw s u) : t = u := by
  obtain ⟨_,_,head,body,tail⟩ := one
  obtain ⟨_,_,head',body',tail'⟩ := two
  rw [head] at head'
  cases head'
  rw [body] at body'
  cases body'
  rw [tail] at tail'
  cases tail'
  rfl

theorem StreamRun.raw (h : StreamRun a inner i out s t es) (_e : Loaded l a) : streamRaw s t := by
  obtain ⟨entry,call,last,_,head,body,tail,_⟩ := h
  have cycles : Handle.RISCV64.steps call.first.context = 17 := by
    unfold Handle.RISCV64.steps Handle.RISCV64.input
    rw [call.first.context.stride.symm,call.context]
    rfl
  have ran := body.2.1
  rw [cycles] at ran
  exact ⟨_,_,head,ran,tail⟩

theorem StreamRun.finish (h : StreamRun a inner i out s t es) (e : Loaded l a) :
    ∃ entry : StreamHandle.RISCV64.Entry (a.calls (streamSite .linuxRV i)) inner (streamCall a i out s),
      StreamHandle.RISCV64.Correct (a.calls (streamSite .linuxRV i)) inner (streamCall a i out s) entry es t ∧
      es.length = 31 := by
  have raw := h.raw e
  obtain ⟨entry,call,run⟩ := h
  obtain ⟨other,⟨u,existsRun⟩,correct⟩ := StreamHandle.RISCV64.complete _ _ _ entry
  have next : StreamRun a inner i out s u (StreamHandle.RISCV64.CallTrace inner (streamCall a i out s)) :=
    ⟨entry,other,existsRun⟩
  have eq := StreamHandle.RISCV64.linux_equal.publicControlAndAddresses.1 _ _ _ entry call _ _ run
  have len := StreamHandle.RISCV64.linux_equal.terminationAndBounds.2 _ _ _ entry call _ _ run
  rw [eq] at len ⊢
  rw [streamUnique raw (next.raw e)]
  exact ⟨entry,correct _ _ existsRun,len⟩

theorem StreamRun.nested (h : StreamRun a inner i out s t es) (e : Loaded l a)
    (rest : Children RAMMachine) (pc : engine.pc s = some (a.b.child .streamHandle)) :
    Route engine .linuxRV a.b (streamChildren a inner rest) [.nested .streamHandle (.inl es)] s t := by
  have present : used .linuxRV .streamHandle := List.mem_map.mpr
    ⟨callSite (streamSite .linuxRV i),List.get_mem _ _,(streamWindow _ _).1⟩
  exact .call .streamHandle present pc (h.raw e) ⟨i,out,h⟩ (fun _ other => streamUnique (h.raw e) other)

end Quic.StreamTell.RISCV64
