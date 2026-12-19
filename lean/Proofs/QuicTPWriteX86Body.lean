import Proofs.QuicTPWriteX86Length

namespace Quic.TPWrite.X86_64

open X86
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

def BodyTrace (a : Invocation os) (x : Input) (es : List (Observation CallLog)) : Prop :=
  ∃ calls, LimitTrace a x calls ∧
    es = calls ++ (idsLog a.b x ++ lengthLog a.b).map Observation.step

variable {es fs : List (Observation CallLog)}

theorem BodyTrace.public (e : Loaded l a) {b : Invocation os} {l' : Load os.profile}
    (f : Loaded l' b) (same : a.b = b.b)
    (h : BodyTrace a x es) (d : BodyTrace b x fs) : es = fs := by
  obtain ⟨cs,left,rfl⟩ := h
  obtain ⟨ds,right,rfl⟩ := d
  rw [left.public e f same right,same]

theorem BodyTrace.limit (h : BodyTrace a x es) (valid : Valid x) : cost charge es ≤ 2139 := by
  obtain ⟨cs,c,rfl⟩ := h
  rw [costAppend,costSteps,List.length_append]
  have := c.limit
  have := idsLength a.b valid
  have : (lengthLog a.b).length = 4 := rfl
  omega

theorem Cursor.body {m₀ : Bytes} (h : Cursor a m [] 32 s)
    (e : Loaded l a) (input : Inputs a.b m₀ x) (initial : Stable os.profile a.b m m₀)
    (packetInit : SamePacket a.b m₀ m) (z : Environment a) :
    ∃ t es, Route engine os.profile a.b (children a) es s t ∧ BodyTrace a x es ∧
      Ready a m m₀ x t := by
  obtain ⟨u,cs,run,trace,c⟩ := h.limitsRun e input initial z
  obtain ⟨v,ids,safe,d,out⟩ := c.ids e input initial
  obtain ⟨t,store,allowed,r⟩ := d.record e initial packetInit out
  have tailRun := ids.append store
  exact ⟨t,_,run.append (.block tailRun (safe.append allowed)),⟨cs,trace,rfl⟩,r⟩

end Quic.TPWrite.X86_64
