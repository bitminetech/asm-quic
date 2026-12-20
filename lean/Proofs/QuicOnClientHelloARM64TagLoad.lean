import Proofs.QuicOnClientHelloTag
import Proofs.QuicOnClientHelloARM64DispatchSites
import Proofs.QuicOnClientHelloARM64Extension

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
variable {q : Offers} {mark cur : Address} {payload xs : Wire} {tag : Nat}

def loadTagLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+856,4,[(.read,cell p b 32,8)]⟩]

theorem loadTagScope (e : Loaded l a) : Scoped os.profile a.b (loadTagLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 856)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 32,8))
      (show reads os.profile a.b (cell os.profile a.b 32) 8 from
        .inr (.inr (.inl (g.frameRead (d := 32) (by cases os <;> decide) (by decide))))))) ?_
  exact .empty

structure Tagged (a : Invocation os) (s : Arm64.State) (off : Nat) (cur : Address)
    (payload xs : Wire) (q : Offers) (mark : Address) (tag : Nat) : Prop where
  data : PayloadAt a s off cur payload xs q mark tag
  code : reg s 10 = BitVec.ofNat 64 tag

theorem loadTag (e : Loaded l a) (c : Children Arm64.State)
    (h : PayloadAt a s 856 cur payload xs q mark tag) :
    ∃ t, Route engine os.profile a.b c ((loadTagLog os.profile a.b).map Observation.step) s t ∧
      Tagged a t 860 cur payload xs q mark tag := by
  have g := h.loop.scan
  have f := g.exit
  have p0 : s.pc = a.b.entry + 856 := f.pc
  have addr : s.sp+32 = cell os.profile a.b 32 := by rw [f.sp];rfl
  have key : s.mem.read64 (s.sp+32) = BitVec.ofNat 64 tag := by
    rw [addr,read_word _ _ (e.geometry.frameFit (d := 32) (by cases os <;> decide))]
    exact h.key
  have r := at_inst856 e f.frame f.live p0
    (Quic.StreamAdvance.ARM64.spAligned_of_mod s (by rw [f.sp];exact e.geometry.fp_aligned))
    (by rw [addr];exact Framed.read e f.frame _ _ (.inr (.inr (.inl (e.geometry.frameRead (d := 32) (by cases os <;> decide) (by decide))))))
  let t := inst856 s
  have p1 : t.pc = a.b.entry + 860 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (loadTagLog os.profile a.b) s t := by
    unfold loadTagLog
    rw [← addr]
    exact r
  exact ⟨_,.block path (loadTagScope e),⟨⟨⟨⟨f.frame,f.live,p1,f.sp,f.ambient,f.bank⟩,
    g.outside,g.deferred,g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,
    h.loop.input,h.loop.cursor⟩,h.input,h.start,h.last,h.size,h.key,h.bound⟩,key⟩

end Quic.OnClientHello.ARM64
