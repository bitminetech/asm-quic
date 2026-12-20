import Proofs.QuicOnClientHelloListHeader
import Proofs.QuicOnClientHelloX86InnerFit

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

def fitPC : ListHeader → Nat
  | .versions => 1219
  | .groups => 1489
  | .shares => 1767

def endPC : ListHeader → Nat
  | .versions => 1232
  | .groups => 1502
  | .shares => 1780

def loopPC : ListHeader → Nat
  | .versions => 1237
  | .groups => 1507
  | .shares => 1785

structure EntriesAt (a : Invocation os) (s : Cpu) (off : Nat) (cur last : Address)
    (xs ys : Wire) (q : Offers) (mark : Address) : Prop where
  scan : ScanAt a s off q mark
  input : Window a.b (bytes s.mem) cur last xs ys
  next : s.regs.rax = cur
  limit : s.regs.r12 = last
  endPtr : wordAt (bytes s.mem) (cell os.profile a.b 16) = last

def storeEndLog (kind : ListHeader) (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+BitVec.ofNat 64 (endPC kind),5,[(.write,cell p b 16,8)]⟩]

theorem saveEnd (kind : ListHeader) (e : Loaded l a) (c : Children Cpu)
    (h : Checked a s (endPC kind) cur last xs ys q mark) :
    ∃ t, Route engine os.profile a.b c ((storeEndLog kind os.profile a.b).map Observation.step) s t ∧
      EntriesAt a t (loopPC kind) cur last xs ys q mark := by
  have g := e.geometry
  have v := h.scan
  have f := v.exit
  let t := {s with mem := s.mem.writeSize .q (s.regs.rsp+16) s.regs.rcx,rip := s.rip+5}
  have ok : writes os.profile a.b (cell os.profile a.b 16) 8 :=
    .inr (.inl (g.frameWord (off := 16) (by cases os <;> decide) (by decide)))
  have scope : Scoped os.profile a.b (storeEndLog kind os.profile a.b) :=
    .cons (g.observed (d := endPC kind) (w := 5) (by rw [size os];cases kind <;> decide) (by decide)
      (singleAccess (x := (.write,cell os.profile a.b 16,8)) ok)) .empty
  have addr : s.regs.rsp+16 = cell os.profile a.b 16 := by rw [f.sp];rfl
  have start := f.pc
  have path : Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp+16,8)]⟩] s t := by
    have atSite : Path engine os.profile a.b
        [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rcx),5⟩] s t := by
      cases kind with
      | versions => exact at_inst1232 e f.frame f.live start
      | groups => exact at_inst1502 e f.frame f.live start
      | shares => exact at_inst1780 e f.frame f.live start
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] using atSite
  rw [start,addr] at path
  obtain ⟨fr,mem⟩ := store_at e f.frame (t := t) (w := last) ok
    (by rw [← addr,← h.endPtr])
  have fit : 16+8 ≤ frame os.profile := by cases os <;> decide
  have edit := Edit.word g fit mem
  have keep : Unpublished os.profile a.b (bytes s.mem) (bytes t.mem) :=
    fun a ok _ => edit.outside g fit a ok
  have pc : t.rip = a.b.entry + BitVec.ofNat 64 (loopPC kind) := by
    change s.rip + 5 = _
    rw [f.pc,BitVec.add_assoc];cases kind <;> rfl
  refine ⟨t,.block path scope,⟨⟨fr,f.live,pc,f.sp,f.ambient,keptLocal g edit (by decide) f.bank⟩,
    v.outside.trans keep,v.deferred.preserved g keep,v.conn,v.limit,v.work,v.tls,v.base,?_,?_,?_,v.direction,?_⟩,
    ⟨h.input.span.preserved g keep,h.input.extent⟩,h.next,h.limit,?_⟩
  · rw [edit.atWord g (by cases os <;> decide) (by decide),v.key]
  · rw [edit.atWord g (by cases os <;> decide) (by decide),v.group]
  · rw [edit.atWord g (by cases os <;> decide) (by decide),v.flags]
  · intro data eq
    rw [edit.atWord g (k := 80) (by cases os <;> decide) (by decide),
        edit.atWord g (k := 88) (by cases os <;> decide) (by decide)]
    exact v.params _ eq
  · rw [mem,Quic.StreamFree.Registered.wordWritten]

end Quic.OnClientHello.X86_64.Inner
