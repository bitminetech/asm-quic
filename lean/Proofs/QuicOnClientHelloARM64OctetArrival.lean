import Proofs.QuicOnClientHelloReply
import Proofs.QuicOnClientHelloARM64OctetPrepare

namespace Quic.OnClientHello.ARM64.Octet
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
open Quic.StreamFree.Registered (wordWritten)

structure Arrived (a : Invocation os) (k : ByteField) (origin t : Arm64.State)
    (cur : Address) (hi : UInt8) : Prop where
  pc : t.pc = a.b.child .rd8
  frame : Framed a t
  live : t.status = .Running
  returning : reg t 30 = resume k a.b
  sp : t.sp = a.b.fp os.profile
  arg : Quic.Rd8.ARM64.input t = slot os.profile a.b 0
  cap : Quic.Rd8.ARM64.availablePtr t = slot os.profile a.b 8
  out : Quic.Rd8.ARM64.output t = slot os.profile a.b 16
  len : Quic.Rd8.ARM64.available t = 1
  kept : ∀ i : BitVec 5, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 9 → i ≠ 30 →
    t.regs.read i = origin.regs.read i
  ambient : t.vregs = origin.vregs
  args : ByteArgs os.profile a.b (bytes origin.mem) (bytes t.mem) cur hi

def invokeLog (k : ByteField) (_p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (callOffset k),4,[]⟩]

theorem arrive (k : ByteField) (e : Loaded l a) (c : Children Arm64.State)
    {cur : Address} {hi : UInt8} {xs : Wire}
    (f : Framed a s) (live : s.status = .Running) (sp : s.sp = a.b.fp os.profile)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k))
    (start : reg s 0 = cur)
    (input : Span a.b (bytes s.mem) cur (hi::xs)) :
    ∃ t, Route engine os.profile a.b c
      ((prepareLog k os.profile a.b cur).map Observation.step ++
       (invokeLog k os.profile a.b).map Observation.step) s t ∧
      Arrived a k s t cur hi := by
  have g := e.geometry
  obtain ⟨u,pre,fr,alive,here,done,stk,arg,cap,out,amb,kept⟩ :=
    prepareByte k e c f live sp pc start input
  let t := callDecoder k u
  have site : u.pc = a.b.entry + BitVec.ofNat 64 (callOffset k) := here
  have target : t.pc = a.b.child .rd8 := by
    change u.pc + distance k = _
    rw [site,branchTarget e]
  have ret : u.pc + 4 = resume k a.b := by
    rw [site,resume,BitVec.add_assoc,BitVec.ofNat_add];rfl
  have call := decoderStep k e fr alive site
  have scope : Scoped os.profile a.b (invokeLog k os.profile a.b) :=
    .cons (g.observed (d := callOffset k) (by rw [size os];cases k <;> decide)
      (by decide) noAccess) .empty
  refine ⟨t,pre.append (.block call scope),target,fr,alive,ret,stk,arg,cap,out,?_,?_,amb,done.args g⟩
  · change u.mem.read64 (reg u 1) = _
    rw [cap,read_word _ _ (g.slotValid (i := 8) (n := 8) (by omega) (by decide))]
    exact done.count
  · intro i n0 n1 n2 n3 ne
    rw [← kept i n0 n1 n2 n3]
    simp only [t,callDecoder,Arm64.RegFile.read,Arm64.RegFile.write,if_neg ne]

end Quic.OnClientHello.ARM64.Octet
