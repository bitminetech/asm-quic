import Proofs.QuicOnClientHelloX86SuiteReject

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

open Quic.OnEE (word_read)

structure SuiteAt (a : Invocation os) (s : Cpu) (cur last : Address) (xs ys : Wire) (mask : Address) (off : Nat) : Prop where
  exit : ExitAt a s off
  outside : ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
    bytes s.mem v.toNat = bytes a.initial.mem v.toNat
  window : Window a.b (bytes s.mem) cur last xs ys
  conn : s.regs.rbx = a.b.connection
  limit : s.regs.r13 = a.b.stop
  work : s.regs.r14 = a.b.work
  tls : s.regs.rbp = a.b.tls
  base : s.regs.r15 = a.b.stateBase
  key : wordAt (bytes s.mem) (cell os.profile a.b 8) = 0
  group : wordAt (bytes s.mem) (cell os.profile a.b 24) = 0
  flags : wordAt (bytes s.mem) (cell os.profile a.b 0) = mask
  direction : s.flags.df = false
  cursor : s.regs.rax = cur
  bound : s.regs.r12 = last
  savedEnd : wordAt (bytes s.mem) (cell os.profile a.b 16) = last

theorem keptLocal {m t : Bytes} {i j : Nat}
    (g : Geometry os.profile a.b) (edit : Edit os.profile a.b m t i j) (limit : j ≤ 104)
    (h : Saved os.profile a.b m (saved a.initial)) :
    Saved os.profile a.b t (saved a.initial) := by
  constructor
  intro k v mem
  have fits : k + 8 ≤ frame os.profile ∧ 104 ≤ k := by
    simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
      cases os <;> decide
  rw [edit.atWord g fits.1 (.inr (Nat.le_trans limit fits.2)),h.value k v mem]

def saveEndLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+373,5,[(.write,cell p b 16,8)]⟩]

theorem saveSuiteEnd (e : Loaded l a) (c : Children Cpu)
    {body : Wire} {n : Nat} (h : SuiteLengthAt a s body 373)
    (value : s.regs.r12 = (a.b.start+2+32+1+2 + BitVec.ofNat 64 n))
    (fits : n ≤ body.length) :
    ∃ t, Route engine os.profile a.b c ((saveEndLog os.profile a.b).map Observation.step) s t ∧
      SuiteAt a t (a.b.start+2+32+1+2) (a.b.start+2+32+1+2 + BitVec.ofNat 64 n)
        (body.take n) (body.drop n) 0 378 := by
  have g := e.geometry
  have f := h.exit
  let t := inst373 s
  have ok : writes os.profile a.b (cell os.profile a.b 16) 8 :=
    .inr (.inl (g.frameWord (off := 16) (by cases os <;> decide) (by decide)))
  have scope : Scoped os.profile a.b (saveEndLog os.profile a.b) :=
    .cons (g.observed (d := 373) (w := 5) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.write,cell os.profile a.b 16,8)) ok)) .empty
  have addr : s.regs.rsp+16 = cell os.profile a.b 16 := by rw [f.sp];rfl
  have path := at_inst373 (s := s) e f.frame f.live f.pc
  simp [observe,Ea.addr,Ea.offset,Regs.get] at path
  change Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp+16,8)]⟩] s t at path
  rw [f.pc,addr] at path
  obtain ⟨frame',mem⟩ := store_at e f.frame (t := t) (w := s.regs.r12) ok
    (by rw [← addr];rfl)
  have fit : 16+8 ≤ frame os.profile := by cases os <;> decide
  have edit := Edit.word g fit mem
  have stay := edit.outside g fit
  have pc : t.rip = a.b.entry + 378 := by
    change s.rip + 5 = _
    rw [f.pc,BitVec.add_assoc];rfl
  have more := h.tail.preserved g (t := bytes t.mem) (fun v ok _ => stay v ok)
  refine ⟨_,.block path scope,⟨frame',f.live,pc,f.sp,f.ambient,keptLocal g edit (by decide) f.bank⟩,
    fun v ok => (stay v ok).trans (h.outside v ok),more.takeWindow fits,
    h.conn,h.limit,h.work,h.tls,h.base,?_,?_,?_,h.direction,h.next,value,?_⟩
  · rw [edit.atWord g (by cases os <;> decide) (by decide),h.key]
  · rw [edit.atWord g (by cases os <;> decide) (by decide),h.group]
  · rw [edit.atWord g (by cases os <;> decide) (by decide),h.flags]
  · rw [mem,Quic.StreamFree.Registered.wordWritten,value]

end Quic.OnClientHello.X86_64
