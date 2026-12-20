import Proofs.QuicOnClientHelloCursor
import Proofs.QuicOnClientHelloARM64Engine
import Proofs.QuicOnClientHelloARM64Enter

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

def shortLog (p : Profile) (b : Buffers) :=
  enterLog p b ++ decodeErrorLog b ++ restoreLog p b

theorem shortRun (e : Loaded l a) (c : Children Arm64.State) (h : a.b.input.size < 2) :
    ∃ t, Route engine os.profile a.b c ((shortLog os.profile a.b).map Observation.step) a.initial t ∧
      First engine os.profile a.b c a.initial t ∧
      (∀ u, First engine os.profile a.b c a.initial u → t = u) ∧
      restores a t ∧ reg t 0 = 306 ∧
      (∀ ctx retry prior, reference ctx retry prior (incomingWire a.b (bytes a.initial.mem)) = (306,prior)) ∧
      ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
        bytes t.mem v.toNat = bytes a.initial.mem v.toNat := by
  obtain ⟨s,init,head⟩ := enter e c
  rw [if_pos h] at head
  obtain ⟨u,err,ready,status,mem⟩ := decodeError e c head.exit
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  have run := (init.append err).append finish
  have first := run.complete e.geometry.separate deterministic (congrArg some abi.1)
  refine ⟨t,?_,first.1,first.2,abi,result,short_reference h _,?_⟩
  · rw [shortLog,List.map_append,List.map_append]
    exact run
  · rw [same,mem]
    exact head.slots.outside

end Quic.OnClientHello.ARM64
