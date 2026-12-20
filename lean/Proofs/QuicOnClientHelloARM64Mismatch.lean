import Proofs.QuicOnClientHelloARM64Short
import Proofs.QuicOnClientHelloARM64VersionTest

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

open Quic.TPRead (Wire)

def checkedLog (p : Profile) (b : Buffers) (α : Type) :=
  legacyLog p b α ++ (compareLog b).map Observation.step

theorem checkVersion (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    {n : Nat} {xs : Wire} (field : OnEE.word (incomingWire a.b (bytes a.initial.mem)) = some (n,xs)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (checkedLog os.profile a.b rest.Log) a.initial t ∧
      LegacyAt a t xs (if n = 771 then 132 else 1980) := by
  obtain ⟨s,start,h,value⟩ := legacyHeader e z rest field
  obtain ⟨_,_,_,_,bound⟩ := OnEE.word_read field
  obtain ⟨t,run,done⟩ := compareVersion e (decodedChildren a rest) h value bound
  exact ⟨_,start.append run,done⟩

def mismatchLog (p : Profile) (b : Buffers) (α : Type) :=
  checkedLog p b α ++ (illegalErrorLog b).map Observation.step ++ (restoreLog p b).map Observation.step

theorem mismatchRun (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    {n : Nat} {xs : Wire} (field : OnEE.word (incomingWire a.b (bytes a.initial.mem)) = some (n,xs))
    (bad : n ≠ 771) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest) (mismatchLog os.profile a.b rest.Log) a.initial t ∧
      First engine os.profile a.b (decodedChildren a rest) a.initial t ∧
      (∀ u, First engine os.profile a.b (decodedChildren a rest) a.initial u → t = u) ∧
      restores a t ∧ reg t 0 = 303 ∧
      (∀ ctx retry prior, reference ctx retry prior (incomingWire a.b (bytes a.initial.mem)) = (303,prior)) ∧
      ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
        bytes t.mem v.toNat = bytes a.initial.mem v.toNat := by
  obtain ⟨s,init,head⟩ := checkVersion e z rest field
  rw [if_neg bad] at head
  let c := decodedChildren a rest
  obtain ⟨u,err,ready,status,mem⟩ := illegalError e c head.exit
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  have run := (init.append err).append finish
  have first := run.complete e.geometry.separate deterministic (congrArg some abi.1)
  refine ⟨t,?_,first.1,first.2,abi,result,badVersion field bad,?_⟩
  · exact run
  · rw [same,mem]
    exact head.outside

end Quic.OnClientHello.ARM64
