import Expected.QuicCvPutARM64
import Proofs.QuicCvPutPlan

namespace Quic.CvPut.ARM64

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def gate : List Site :=
  [⟨0,4,.size⟩,
   ⟨4,4,.pure⟩,
   ⟨8,4,.pure⟩]

def common : List Site :=
  [⟨12,4,.pure⟩,
   ⟨16,4,.store 8 8⟩,
   ⟨20,4,.pure⟩,
   ⟨24,4,.store 16 8⟩,
   ⟨28,4,.pure⟩,
   ⟨32,4,.pure⟩,
   ⟨36,4,.pure⟩,
   ⟨40,4,.pure⟩,
   ⟨44,4,.store 24 8⟩,
   ⟨48,4,.store 32 8⟩,
   ⟨52,4,.store 40 8⟩,
   ⟨56,4,.store 48 8⟩,
   ⟨60,4,.store 56 8⟩,
   ⟨64,4,.store 64 8⟩,
   ⟨68,4,.store 72 8⟩,
   ⟨72,4,.store 80 8⟩,
   ⟨76,4,.pure⟩,
   ⟨80,4,.pure⟩,
   ⟨84,4,.pure⟩,
   ⟨88,4,.pure⟩,
   ⟨92,4,.store 88 8⟩,
   ⟨96,4,.role⟩,
   ⟨100,4,.pure⟩]

def serverPart : List Site :=
  [⟨104,4,.pure⟩,
   ⟨108,4,.pure⟩,
   ⟨112,4,.pure⟩,
   ⟨116,4,.pure⟩,
   ⟨120,4,.pure⟩]

def clientPart : List Site :=
  [⟨124,4,.pure⟩,
   ⟨128,4,.pure⟩,
   ⟨132,4,.pure⟩,
   ⟨136,4,.pure⟩]

def rest : List Site :=
  [⟨140,4,.store 96 8⟩,
   ⟨144,4,.pure⟩,
   ⟨148,4,.pure⟩,
   ⟨152,4,.pure⟩,
   ⟨156,4,.pure⟩,
   ⟨160,4,.store 104 8⟩,
   ⟨164,4,.pure⟩,
   ⟨168,4,.pure⟩,
   ⟨172,4,.pure⟩,
   ⟨176,4,.pure⟩,
   ⟨180,4,.store 112 8⟩,
   ⟨184,4,.pure⟩,
   ⟨188,4,.store 120 2⟩,
   ⟨192,4,.pure⟩,
   ⟨196,4,.pure⟩]

def turn (i : Nat) : List Site :=
  [⟨200,4,.digest i⟩,
   ⟨204,4,.store (122 + i) 1⟩,
   ⟨208,4,.pure⟩,
   ⟨212,4,.pure⟩]

def finish : List Site :=
  [⟨216,4,.pure⟩,
   ⟨220,4,.pure⟩]

def reject : List Site :=
  [⟨224,4,.pure⟩,
   ⟨228,4,.pure⟩]

def loop : Nat → Nat → List Site
  | _,0 => []
  | i,n+1 => turn i ++ loop (i+1) n

def path (ok server : Bool) : List Site :=
  gate ++ if ok then common ++ (if server then serverPart else clientPart) ++ rest ++ loop 0 32 ++ finish
    else reject

def plan (k : Public) := events k (path (decide (requiredSize ≤ k.capacity)) k.server)

def allowed (s : Site) := decide (s.width = 4 ∧ s.pc % 4 = 0 ∧ s.pc / 4 < words.length)

theorem planBounds (ok server : Bool) :
    (path ok server).all (Site.safe 232 0 ok) = true ∧ (path ok server).length ≤ 192 ∧
    (path ok server).all allowed = true := by
  cases ok <;> cases server <;> decide +kernel

end Quic.CvPut.ARM64
