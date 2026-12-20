import Proofs.QuicOnEEScratch
import Proofs.QuicOnEERISCV64TLSSites

noncomputable section
namespace Quic.OnEE.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnEE.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {payload xs : Wire} {i : Nat}

theorem localBank {m t : Bytes} (change : LocalChange .linuxRV a.b m t)
    (h : Saved .linuxRV a.b m (saved a.initial)) :
    Saved .linuxRV a.b t (saved a.initial) := by
  constructor
  intro i v mem
  have fit : i + 8 ≤ frame .linuxRV ∧ (i + 8 ≤ decoderOffset .linuxRV ∨ decoderEnd .linuxRV ≤ i) := by
    simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
      decide
  rw [change.word i fit.1 fit.2,h.value i v mem]

structure Staging (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (off : Nat) (cur : Address) (payload xs : Wire)
    (q : Pending) (mark : Address) (i : Nat) : Prop where
  loop : LoopAt l a s off (endOf cur payload) xs q mark
  input : Span a.b (bytes a s) cur (payload ++ xs)
  size : payload.length = 9
  count : wordAt (bytes a s) (slot .linuxRV a.b 0) = 9
  copied : Copied a.b (bytes a s) payload i

structure CopyAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (cur : Address) (payload xs : Wire)
    (q : Pending) (mark : Address) (i : Nat) : Prop where
  stage : Staging l a s 252 cur payload xs q mark i
  src : HasWord s 10 (plus cur i)
  dst : HasWord s 7 (plus a.b.tls i)
  left : HasWord s 5 (BitVec.ofNat 64 (9 - i))
  base : HasWord s 6 a.b.tls

theorem loopChange {t : RAMMachine} {off next : Nat} (e : Loaded l a)
    (h : LoopAt l a s off cur xs q mark)
    (change : LocalChange .linuxRV a.b (bytes a s) (bytes a t))
    (pc : At (a := a) l t next)
    (keep : ∀ {j val}, j ∈ [2,9,18,19,20,21,24,26] → HasWord s j val → HasWord t j val) :
    LoopAt l a t next cur xs q mark := by
  have g := h.scan
  have f := g.exit
  have bank := localBank change f.bank
  refine ⟨⟨⟨pc,keep (by decide) f.sp,bank⟩,g.outside.trans change.kept,
    g.deferred.preserved e.geometry change.kept,keep (by decide) g.conn,keep (by decide) g.limit,
    keep (by decide) g.work,keep (by decide) g.flags,?_⟩,
    h.input.preserved e.geometry change.kept,keep (by decide) h.cursor⟩
  intro data eq
  obtain ⟨lo,hi⟩ := g.params data eq
  exact ⟨keep (by decide) lo,keep (by decide) hi⟩

end Quic.OnEE.RISCV64
