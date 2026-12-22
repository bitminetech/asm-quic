import Proofs.QuicPeerIDOkX86Copy
import Proofs.QuicTlsHashX86_64Native
namespace Quic.PeerIDOk.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}

open Crypto.X86_64
open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Native (unchanged frame_start inside)

attribute [local irreducible] Crypto.X86_64.fetch X86.step dataAccesses callEvents

def bytes (s : Cpu) := memoryBytes s.mem (s.regs.rdi + 24) (s.mem.readSize .q (s.regs.rdi + 16)).toNat
def message (s : Cpu) : ByteList := ⟨152,24,(bytes s).toByteArray⟩

theorem byteCount (s : Cpu) : (message s).bytes.size = (s.mem.readSize .q (s.regs.rdi + 16)).toNat := by
  simp [message,bytes,memoryBytes]

theorem payload (s : Cpu) (i : Fin (message s).bytes.size) :
    s.mem.read (s.regs.get .rdi+BitVec.ofNat 64 ((message s).offset+i.val)) =
    ((message s).bytes.get! i.val).toBitVec := by
  change s.mem.read (s.regs.rdi+BitVec.ofNat 64 (24+i.val)) = ((bytes s).toByteArray.get! i.val).toBitVec
  rw [BitVec.ofNat_add,← BitVec.add_assoc]
  have small := Nat.lt_of_lt_of_eq i.isLt (byteCount s)
  have inRange : i.val < (List.range (s.mem.readSize .q (s.regs.rdi + 16#64)).toNat).length := by simpa using small
  simp [ByteArray.get!,bytes,memoryBytes]
  rw [List.getElem?_eq_getElem inRange]
  simp

theorem digest_read {s t : Cpu} (bound : (message s).bytes.size < 2^61) (result : CallResult s t (message s)) :
    memoryBytes t.mem s.regs.rsi 32 = (digest s.mem s.regs.rdi).toList := by
  have eq := result.digest
  simp only [Crypto.Reference.sha256,Crypto.Reference.digest,if_neg (Nat.not_le.mpr bound),
    Quic.TlsHash.Bridge.digest_eq] at eq
  change _ = (EthLib.Cryptography.Hash.Sha256.hash32 (message s).bytes).toList
  apply List.ext_getElem
  · simp [memoryBytes]
  · intro i hi hj
    have small : i < 32 := by simpa [memoryBytes] using hi
    have read := congrArg (fun v : Vector (BitVec 8) 32 => v[i]) eq
    simp only [Crypto.ARM64.Imported.memoryBytes32,Vector.getElem_ofFn,Vector.getElem_map] at read
    simp [memoryBytes]
    exact congrArg UInt8.ofBitVec read

theorem post {base s t} (entry : CallerEntry base s (message s) 152)
    (lo : 504 ≤ s.regs.rsp.toNat)
    (result : CallResult s t (message s))
    (run : ObservedExecution base s (callEvents base s (message s)) t) : ShaReturn s t := by
  refine ⟨result.pc, result.stack, result.live, result.status, ?_, digest_read entry.bound result, ?_⟩
  · exact Prod.ext (result.saved 0) (Prod.ext (result.saved 1) (Prod.ext (result.saved 2)
      (Prod.ext (result.saved 3) (Prod.ext (result.saved 4) (result.saved 5)))))
  · intro p dst stack
    apply unchanged run (sha256_data_within entry) p
    change ¬ ((Region.mk s.regs.rsi 32).Contains p ∨ (Region.mk (frameBase s) 504).Contains p)
    simp only [Region.Contains,frame_start lo]
    unfold outside at *
    omega


structure Entered (win : Bool) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = shaPC win base
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = s.regs.rsp-352
  bp : t.regs.rbp = tls s
  arg : t.regs.rdi = buf s
  dst : t.regs.rsi = digestPtr s
  ret : continuation t = base+286
  stable : Stable s t.mem
  headers : t.mem.readSize .q (buf s) = 152 ∧ t.mem.readSize .q (buf s+8) = 24 ∧
    t.mem.readSize .q (buf s+16) = BitVec.ofNat 64 (size s)
  data : collect t.mem.read (buf s+24) (size s) = collect s.mem.read (host s) (size s)
  tag : t.mem.read (loc s 190) = 18 ∧ t.mem.read (loc s 191) = 32

theorem Entered.size (h : Entered win base s t) : (message t).bytes.size = size s := by
  rw [byteCount,h.arg,h.headers.2.2];exact Nat.mod_eq_of_lt (BitVec.isLt _)

theorem Entered.spNat (h : Entered win base s t) (e : Entry win base s) :
    t.regs.rsp.toNat = s.regs.rsp.toNat - 352 := by
  rw [h.sp]
  exact slotNat e (n:=44) (by decide)

theorem setup (e : Entry win base s) (h : Entered win base s t) :
    CallerEntry (shaPC win base) t (message t) 152 := by
  have lower := e.stackLower
  have upper := e.stackUpper
  have align := e.stackAlign
  have sp := h.spNat e
  have start : (frameBase t).toNat = s.regs.rsp.toNat - 856 := by rw [frame_start (by omega),sp]; omega
  have arg : t.regs.rdi.toNat = s.regs.rsp.toNat - 312 := by
    rw [h.arg];exact slotNat e (n:=39) (by decide)
  have dst : t.regs.rsi.toNat = s.regs.rsp.toNat - 152 := by
    rw [h.dst];exact slotNat e (n:=19) (by decide)
  have fits : (message t).bytes.size ≤ 152-24 := by rw [h.size];exact e.hostBound
  refine ⟨h.live,h.pc,?_,⟨Nat.le_refl 24,(by decide : 24 % 8 = 0),(by decide : 24 ≤ 152),fits⟩,
    (by decide : 152 < 2^64),Nat.le_refl _,Nat.lt_of_le_of_lt fits (by decide),
    ?_,?_,?_,?_,?_,e.shaEnd,?_,?_,?_,?_,?_,e.shaCanonical,?_,?_,?_,(byteCount t).symm,payload t⟩
  · intro i hi
    have here := Crypto.ARM64.Imported.caller_region_contains_offset
      (imageRegion (shaPC win base)) e.shaEnd i hi
    exact (h.stable.away e (e.shaSeparate _ here)).trans (e.shaLoaded i hi)
  · change t.regs.rsp.toNat % 16 = 8
    omega
  · change t.regs.rdi.toNat % 8 = 0
    omega
  · change t.regs.rdi.toNat + 152 ≤ 2^64
    omega
  · change t.regs.rsi.toNat + 32 ≤ 2^64
    omega
  · change (frameBase t).toNat + 512 ≤ 2^64
    omega
  · intro p both
    change inside p t.regs.rdi 152 ∧ inside p (frameBase t) 512 at both
    unfold inside at both;omega
  · intro p both
    have away := e.shaSeparate p both.1
    have here : inside p (frameBase t) 512 := both.2
    unfold free stackFree outside at away
    unfold inside at here;omega
  · intro p both
    change inside p (frameBase t) 512 ∧ inside p t.regs.rsi 32 at both
    unfold inside at both;omega
  · intro p both
    have away := e.shaSeparate p both.1
    have here : inside p t.regs.rsi 32 := both.2
    unfold free stackFree outside at away
    unfold inside at here;omega
  · intro p both
    change inside p t.regs.rdi 152 ∧ inside p t.regs.rsi 32 at both
    unfold inside at both;omega
  · change canonical (continuation t) = true
    rw [h.ret];exact e.codeValid 286 (by decide)
  · change t.mem.readSize .q t.regs.rdi = 152
    rw [h.arg];exact h.headers.1
  · change t.mem.readSize .q (t.regs.rdi+8) = 24
    rw [h.arg];exact h.headers.2.1

#print axioms setup
end Quic.PeerIDOk.X86_64
