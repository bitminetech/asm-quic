import Proofs.QuicOnClientHelloTag
import Proofs.QuicOnClientHelloX86DispatchSites
import Proofs.QuicOnClientHelloX86Extension

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {payload xs : Wire} {tag : Nat}

def loadTagLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1075,5,[(.read,cell p b 72,8)]⟩]

theorem loadTagScope (e : Loaded l a) : Scoped os.profile a.b (loadTagLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1075)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 72,8))
      (show reads os.profile a.b (cell os.profile a.b 72) 8 from
        .inr (.inr (.inl (g.frameRead (d := 72) (by cases os <;> decide) (by decide))))))) ?_
  exact .empty

structure Tagged (a : Invocation os) (s : Cpu) (off : Nat) (cur : Address)
    (payload xs : Wire) (q : Offers) (mark : Address) (tag : Nat) : Prop where
  data : PayloadAt a s off cur payload xs q mark tag
  code : s.regs.r8 = BitVec.ofNat 64 tag

theorem loadTag (e : Loaded l a) (c : Children Cpu)
    (h : PayloadAt a s 1075 cur payload xs q mark tag) :
    ∃ t, Route engine os.profile a.b c ((loadTagLog os.profile a.b).map Observation.step) s t ∧
      Tagged a t 1080 cur payload xs q mark tag := by
  have g := h.loop.scan
  have f := g.exit
  have p0 : s.rip = a.b.entry + 1075 := f.pc
  have addr : s.regs.rsp+72 = cell os.profile a.b 72 := by rw [f.sp];rfl
  have key : s.mem.readSize .q (s.regs.rsp+72) = BitVec.ofNat 64 tag := by
    rw [addr,read_word _ _ (e.geometry.frameFit (d := 72) (by cases os <;> decide))]
    exact h.key
  have r := at_inst1075 e f.frame f.live p0
  let t := inst1075 s
  have p1 : t.rip = a.b.entry + 1080 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (loadTagLog os.profile a.b) s t := by
    unfold loadTagLog
    rw [← addr]
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,p0,t] using r
  exact ⟨_,.block path (loadTagScope e),⟨⟨⟨⟨f.frame,f.live,p1,f.sp,f.ambient,f.bank⟩,
    g.outside,g.deferred,g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,
    h.loop.input,h.loop.cursor⟩,h.input,h.start,h.last,h.size,h.key,h.bound⟩,key⟩

end Quic.OnClientHello.X86_64
