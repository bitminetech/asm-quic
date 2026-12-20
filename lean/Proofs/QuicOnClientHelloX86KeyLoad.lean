import Proofs.QuicOnClientHelloX86KeyLoadSites

namespace Quic.OnClientHello.X86_64.Inner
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
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

variable {payload : Wire} {tag : Nat}

def loadGroupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+2036,5,[(.read,cell p b 72,8)]⟩]

theorem loadGroupScope (e : Loaded l a) : Scoped os.profile a.b (loadGroupLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2036)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 72,8))
      (show reads os.profile a.b (cell os.profile a.b 72) 8 from
        .inr (.inr (.inl (g.frameRead (d := 72) (by cases os <;> decide) (by decide))))))) ?_
  exact .empty

structure GroupAt (a : Invocation os) (s : Cpu) (off : Nat)
    (cur last : Address) (payload xs ys : Wire) (q : Offers) (mark : Address) (tag : Nat) : Prop where
  data : KeyAt a s off cur last payload xs ys q mark
  code : s.regs.r8 = BitVec.ofNat 64 tag
  small : tag < 65536

theorem loadGroup (e : Loaded l a) (c : Children Cpu)
    (h : KeyAt a s 2036 cur last payload xs ys q mark)
    (stored : TagAt a s tag) (small : tag < 65536) :
    ∃ t, Route engine os.profile a.b c ((loadGroupLog os.profile a.b).map Observation.step) s t ∧
      GroupAt a t 2041 cur last payload xs ys q mark tag := by
  have g := h.scan
  have f := g.exit
  have p0 : s.rip = a.b.entry + 2036 := f.pc
  have addr : s.regs.rsp+72 = cell os.profile a.b 72 := by rw [f.sp];rfl
  have key : s.mem.readSize .q (s.regs.rsp+72) = BitVec.ofNat 64 tag := by
    rw [addr,read_word _ _ (e.geometry.frameFit (d := 72) (by cases os <;> decide))]
    exact stored
  have r := at_inst2036 e f.frame f.live p0
  let t := inst2036 s
  have p1 : t.rip = a.b.entry + 2041 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (loadGroupLog os.profile a.b) s t := by
    unfold loadGroupLog
    rw [← addr]
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,p0,t] using r
  exact ⟨_,.block path (loadGroupScope e),⟨⟨⟨f.frame,f.live,p1,f.sp,f.ambient,f.bank⟩,
    g.outside,g.deferred,g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,
    h.input,h.start,h.size,h.limit,h.endPtr,h.next,h.bound⟩,key,small⟩

end Quic.OnClientHello.X86_64.Inner
